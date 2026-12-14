#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Pardus Okul Bilgisayar Laboratuvarı — Veyon Kurulum, Adlandırma ve IP Takip Yardımcısı

Tek dosyalı, harici pip bağımlılığı olmayan (yalnızca Python standart kütüphanesi
ve Pardus sistem araçlarını kullanan) Tkinter masaüstü uygulaması.

Önemli Tasarım İlkesi:
- Açılışta veya arka planda hiçbir ağ taraması ya da sistem komutu otomatik çalışmaz.
- Tüm ana işlemler yalnızca kullanıcı ilgili butona bastığında tetiklenir.
"""

from __future__ import annotations

import concurrent.futures
import copy
from datetime import datetime
import ipaddress
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading

try:
    import tkinter as tk
    from tkinter import messagebox, scrolledtext, ttk

    TK_AVAILABLE = True
    TK_IMPORT_ERROR: Exception | None = None
except ImportError as exc:  # pragma: no cover - Pardus'ta python3-tk eksikse yakalanır
    tk = None  # type: ignore[assignment]
    messagebox = None  # type: ignore[assignment]
    scrolledtext = None  # type: ignore[assignment]
    ttk = None  # type: ignore[assignment]
    TK_AVAILABLE = False
    TK_IMPORT_ERROR = exc


def get_app_dir() -> Path:
    """
    Uygulamanın bulunduğu gerçek klasörü döndürür.
    PyInstaller --onefile ile paketlendiğinde `/tmp/_MEI...` yerine
    çalıştırılabilir dosyanın (USB/yerel disk) bulunduğu klasörü kullanır.
    """
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


def get_data_file() -> Path:
    """Kayıt JSON dosyasının taşınabilir tam yolunu döndürür."""
    return get_app_dir() / "bilgisayar_listesi.json"


SCRIPT_DIR = get_app_dir()
DATA_FILE = get_data_file()
DEFAULT_SUBNET = "192.168.23.0/24"

HOSTNAME_REGEX = re.compile(r"^[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?$")
MAC_REGEX = re.compile(r"^[0-9A-Fa-f]{2}(?::[0-9A-Fa-f]{2}){5}$")
VIRTUAL_IFACE_PREFIXES = (
    "lo",
    "docker",
    "veth",
    "virbr",
    "br-",
    "tun",
    "tap",
    "wg",
    "tailscale",
    "zt",
    "vmnet",
    "vboxnet",
    "cni",
    "flannel",
    "cali",
    "podman",
    "lxc",
    "lxd",
    "dummy",
)

VEYON_PROBE_PORT = 11100
SCAN_WORKERS = 64


# ---------------------------------------------------------------------------
# Doğrulama ve Biçimlendirme Yardımcıları
# ---------------------------------------------------------------------------


def now_str() -> str:
    """Okunabilir yerel tarih-saat damgası döndürür."""
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def normalize_mac(mac: str) -> str:
    """MAC adresini AA:BB:CC:DD:EE:FF biçimine dönüştürür; geçersizse boş döner."""
    if not isinstance(mac, str):
        return ""
    cleaned = mac.strip().replace("-", ":").upper()
    if not MAC_REGEX.match(cleaned):
        return ""
    if cleaned == "00:00:00:00:00:00":
        return ""
    return cleaned


def validate_hostname(name: str) -> tuple[bool, str]:
    """Linux/RFC 1123 kurallarına göre bilgisayar adını doğrular."""
    if not isinstance(name, str):
        return False, "Bilgisayar adı metin olmalıdır."
    trimmed = name.strip()
    if not trimmed:
        return False, "Yeni bilgisayar adı boş bırakılamaz."
    if len(trimmed) > 63:
        return False, "Bilgisayar adı en fazla 63 karakter olabilir."
    if not HOSTNAME_REGEX.match(trimmed):
        return (
            False,
            "Geçersiz bilgisayar adı. Yalnızca İngilizce harf (a-z, A-Z), rakam (0-9) "
            "ve tire (-) kullanın; boşluk, alt çizgi (_), nokta veya Türkçe karakter "
            "içermemelidir ve tire ile başlayıp bitemez.\nÖrnek: lab-pc-01",
        )
    return True, ""


def validate_subnet(subnet_str: str) -> tuple[ipaddress.IPv4Network | None, str]:
    """Hedef IPv4 alt ağını doğrular (en fazla /20 genişliğinde)."""
    if not isinstance(subnet_str, str) or not subnet_str.strip():
        return None, "Hedef ağ adresi boş olamaz (örnek: 192.168.23.0/24)."
    try:
        network = ipaddress.ip_network(subnet_str.strip(), strict=False)
    except ValueError as exc:
        return None, f"Geçersiz ağ adresi '{subnet_str}': {exc}"
    if not isinstance(network, ipaddress.IPv4Network):
        return None, "Yalnızca IPv4 alt ağları desteklenmektedir (örnek: 192.168.23.0/24)."
    if network.prefixlen < 20:
        return (
            None,
            f"Alt ağ çok geniş (/{network.prefixlen}). Yerel tarama için en az /20 "
            "veya daha küçük bir ağ girin (örnek: 192.168.23.0/24).",
        )
    return network, ""


def _is_usable_ipv4(ip_str: str) -> bool:
    """Loopback (127.x) ve link-local (169.254.x) dışındaki geçerli IPv4'leri kabul eder."""
    try:
        addr = ipaddress.IPv4Address(ip_str.strip())
    except ValueError:
        return False
    return not (addr.is_loopback or addr.is_link_local or addr.is_unspecified)


def _ip_in_network(ip_str: str, network: ipaddress.IPv4Network | None) -> bool:
    if not ip_str or network is None:
        return False
    try:
        return ipaddress.IPv4Address(ip_str) in network
    except ValueError:
        return False


# ---------------------------------------------------------------------------
# JSON Kayıt Katmanı (Atomik Yazma ve Bozuk Dosya Koruması)
# ---------------------------------------------------------------------------


def _default_data() -> dict:
    return {"subnet": DEFAULT_SUBNET, "computers": []}


def _normalize_computer_record(raw: dict) -> dict | None:
    if not isinstance(raw, dict):
        return None
    mac = normalize_mac(str(raw.get("mac", "")))
    if not mac:
        return None
    hostname = str(raw.get("hostname", "")).strip() or "bilinmiyor"
    ip = str(raw.get("ip", "")).strip()
    interface = str(raw.get("interface", "")).strip()
    status = str(raw.get("status", "Bilinmiyor")).strip() or "Bilinmiyor"
    last_updated = str(raw.get("last_updated", "")).strip()
    return {
        "hostname": hostname,
        "mac": mac,
        "ip": ip,
        "interface": interface,
        "status": status,
        "last_updated": last_updated,
    }


def load_data(path: Path) -> tuple[dict, str | None, bool]:
    """
    Kayıt dosyasını okur. Dosya yoksa yeni dosya oluşturmadan boş yapı döndürür.

    Dönüş: (veri_sözlüğü, uyarı_mesajı_veya_None, bozuk_dosya_yedeklenmeli_mi)
    """
    if not path.exists():
        return _default_data(), None, False

    try:
        raw_text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return (
            _default_data(),
            f"Kayıt dosyası okunamadı ({path}): {exc}",
            False,
        )

    if not raw_text.strip():
        return (
            _default_data(),
            f"Kayıt dosyası boş ({path.name}). Kaydettiğinizde yeni dosya oluşturulacak.",
            True,
        )

    try:
        parsed = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        return (
            _default_data(),
            f"Kayıt dosyası bozuk JSON formatında ({path.name}): {exc}\n"
            "Mevcut dosya korunuyor; yeni kayıt yaptığınızda bozuk dosya yedeklenecektir.",
            True,
        )

    if not isinstance(parsed, dict) or not isinstance(parsed.get("computers"), list):
        return (
            _default_data(),
            f"Kayıt dosyası beklenen şemada değil ({path.name}).\n"
            "Mevcut dosya korunuyor; yeni kayıt yaptığınızda bozuk dosya yedeklenecektir.",
            True,
        )

    subnet_raw = str(parsed.get("subnet", DEFAULT_SUBNET)).strip() or DEFAULT_SUBNET
    net, _ = validate_subnet(subnet_raw)
    subnet = str(net) if net is not None else DEFAULT_SUBNET

    seen_macs: set[str] = set()
    computers: list[dict] = []
    skipped = 0
    for item in parsed["computers"]:
        rec = _normalize_computer_record(item)
        if rec is None or rec["mac"] in seen_macs:
            skipped += 1
            continue
        seen_macs.add(rec["mac"])
        computers.append(rec)

    warning = None
    if skipped > 0:
        warning = f"Kayıt dosyasında geçersiz veya mükerrer {skipped} satır atlandı."

    return {"subnet": subnet, "computers": computers}, warning, False


def save_data(path: Path, data: dict, backup_corrupt: bool = False) -> Path | None:
    """
    Veriyi geçici dosya üzerinden atomik olarak JSON dosyasına yazar.
    Bozuk mevcut dosya varsa önce .bozuk.<zaman>.bak olarak yedekler.
    """
    path.parent.mkdir(parents=True, exist_ok=True)
    backup_path: Path | None = None

    if backup_corrupt and path.exists():
        stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        backup_path = path.with_name(f"{path.name}.bozuk.{stamp}.bak")
        shutil.copy2(path, backup_path)

    payload = {
        "subnet": str(data.get("subnet", DEFAULT_SUBNET)).strip() or DEFAULT_SUBNET,
        "computers": [
            {
                "hostname": str(c.get("hostname", "")).strip(),
                "mac": normalize_mac(str(c.get("mac", ""))) or str(c.get("mac", "")),
                "ip": str(c.get("ip", "")).strip(),
                "interface": str(c.get("interface", "")).strip(),
                "status": str(c.get("status", "Bilinmiyor")).strip() or "Bilinmiyor",
                "last_updated": str(c.get("last_updated", "")).strip(),
            }
            for c in data.get("computers", [])
        ],
    }

    fd, tmp_name = tempfile.mkstemp(
        prefix=f".{path.name}.",
        suffix=".tmp",
        dir=str(path.parent),
    )
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False, indent=2)
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_path, path)
    except Exception:
        try:
            if tmp_path.exists():
                tmp_path.unlink()
        except OSError:
            pass
        raise

    return backup_path


# ---------------------------------------------------------------------------
# Yerel Bilgisayar ve Ağ Arayüzü Tespiti (Yalnızca Butonla Çağrılır)
# ---------------------------------------------------------------------------


def _clean_subprocess_env() -> dict[str, str]:
    """
    PyInstaller --onefile içinde sistem araçlarını çalıştırırken
    /_MEI... kütüphane yollarının sistem ikili dosyalarını bozmasını önler.
    """
    env = os.environ.copy()
    if getattr(sys, "frozen", False):
        orig_ld = env.pop("LD_LIBRARY_PATH_ORIG", None)
        if orig_ld is not None:
            env["LD_LIBRARY_PATH"] = orig_ld
        else:
            env.pop("LD_LIBRARY_PATH", None)
    return env


def _resolve_system_tool(name: str) -> str:
    """Masaüstü başlatıcılarında eksik PATH olsa bile sistem aracını bulur."""
    found = shutil.which(name)
    if found:
        return found
    for base in ("/usr/bin", "/bin", "/usr/sbin", "/sbin"):
        candidate = Path(base) / name
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    return name


def _run_cmd(cmd: list[str], timeout: float = 5.0) -> subprocess.CompletedProcess:
    return subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
        env=_clean_subprocess_env(),
    )


def get_local_hostname() -> str:
    """Bilgisayarın mevcut static hostname bilgisini okur."""
    try:
        res = _run_cmd([_resolve_system_tool("hostnamectl"), "--static"], timeout=3.0)
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass

    name = socket.gethostname().strip()
    if "." in name:
        name = name.split(".", 1)[0]
    return name or "localhost"


def is_virtual_interface(iface: str) -> bool:
    """Loopback ve sanal/tünel/köprü ağ arayüzlerini ayırır."""
    low = iface.strip().lower()
    if not low:
        return True
    if low == "lo":
        return True
    return any(low.startswith(prefix) for prefix in VIRTUAL_IFACE_PREFIXES)


def is_wireless_interface(iface: str) -> bool:
    """Arayüzün kablosuz (Wi-Fi) olup olmadığını sysfs ve adlandırmadan tespit eder."""
    sys_iface = Path("/sys/class/net") / iface
    try:
        if (sys_iface / "wireless").exists() or (sys_iface / "phy80211").exists():
            return True
    except OSError:
        pass
    low = iface.strip().lower()
    return low.startswith(("wl", "wlan", "wlp"))


def _read_sysfs_mac(iface: str) -> str:
    addr_path = Path("/sys/class/net") / iface / "address"
    try:
        if addr_path.exists():
            return normalize_mac(addr_path.read_text(encoding="utf-8").strip())
    except OSError:
        pass
    return ""


def parse_ip_addr_json(raw_json: str) -> list[dict]:
    """`ip -j addr show` JSON çıktısını arayüz listesine dönüştürür."""
    data = json.loads(raw_json)
    if not isinstance(data, list):
        return []
    result: list[dict] = []
    for entry in data:
        if not isinstance(entry, dict):
            continue
        ifname = str(entry.get("ifname", "")).strip()
        if not ifname:
            continue
        operstate = str(entry.get("operstate", "UNKNOWN")).strip().upper()
        flags = [str(f).upper() for f in entry.get("flags", []) if isinstance(f, str)]
        if operstate == "UNKNOWN" and "UP" in flags and "LOWER_UP" in flags:
            operstate = "UP"
        mac = normalize_mac(str(entry.get("address", ""))) or _read_sysfs_mac(ifname)
        ipv4_list: list[str] = []
        for addr_info in entry.get("addr_info", []):
            if not isinstance(addr_info, dict):
                continue
            if addr_info.get("family") == "inet":
                local_ip = str(addr_info.get("local", "")).strip()
                if _is_usable_ipv4(local_ip) and local_ip not in ipv4_list:
                    ipv4_list.append(local_ip)
        result.append(
            {
                "ifname": ifname,
                "operstate": operstate,
                "mac": mac,
                "ipv4_list": ipv4_list,
            }
        )
    return result


def parse_ip_addr_text(raw_text: str) -> list[dict]:
    """`ip addr show` düz metin çıktısını yedek olarak ayrıştırır."""
    interfaces: list[dict] = []
    current: dict | None = None
    header_re = re.compile(r"^\d+:\s+([^:@\s]+)(?:@[^:\s]+)?:\s+<([^>]*)>(.*)$")
    mac_re = re.compile(r"^\s*link/\S+\s+([0-9A-Fa-f:]{17})\b")
    inet_re = re.compile(r"^\s*inet\s+(\d+\.\d+\.\d+\.\d+)(?:/\d+)?\b")

    for line in raw_text.splitlines():
        hm = header_re.match(line)
        if hm:
            if current is not None:
                interfaces.append(current)
            ifname = hm.group(1).strip()
            flags = {f.strip().upper() for f in hm.group(2).split(",") if f.strip()}
            rest = hm.group(3)
            state_m = re.search(r"\bstate\s+(\S+)", rest)
            operstate = state_m.group(1).upper() if state_m else "UNKNOWN"
            if operstate == "UNKNOWN" and "UP" in flags and "LOWER_UP" in flags:
                operstate = "UP"
            current = {
                "ifname": ifname,
                "operstate": operstate,
                "mac": _read_sysfs_mac(ifname),
                "ipv4_list": [],
            }
            continue

        if current is None:
            continue

        mm = mac_re.match(line)
        if mm:
            norm = normalize_mac(mm.group(1))
            if norm:
                current["mac"] = norm
            continue

        im = inet_re.match(line)
        if im:
            ip = im.group(1).strip()
            if _is_usable_ipv4(ip) and ip not in current["ipv4_list"]:
                current["ipv4_list"].append(ip)

    if current is not None:
        interfaces.append(current)
    return interfaces


def select_best_interface(
    interfaces: list[dict],
    preferred_subnet: str = DEFAULT_SUBNET,
) -> dict:
    """
    Fiziksel ağ arayüzleri arasından öncelik sırasına göre en uygun olanını seçer:
      1. Kablolu + UP + hedef alt ağ IPv4
      2. Kablolu + UP + herhangi bir IPv4
      3. Kablolu + hedef alt ağ IPv4
      4. Kablolu + herhangi bir IPv4
      5. Kablosuz + UP + hedef alt ağ IPv4
      6. Kablosuz + UP + herhangi bir IPv4
      7. Kablolu + UP (IPv4 olmasa da)
      8. Geçerli MAC'e sahip diğer fiziksel arayüzler
    """
    pref_net, _ = validate_subnet(preferred_subnet)
    candidates: list[dict] = []
    all_local_mac_ips: dict[str, str] = {}

    for iface in interfaces:
        ifname = str(iface.get("ifname", "")).strip()
        if not ifname or is_virtual_interface(ifname):
            continue
        mac = normalize_mac(str(iface.get("mac", "")))
        if not mac:
            continue

        operstate = str(iface.get("operstate", "UNKNOWN")).upper()
        is_up = operstate == "UP"
        wireless = bool(iface.get("is_wireless", is_wireless_interface(ifname)))
        ipv4_list = [ip for ip in iface.get("ipv4_list", []) if _is_usable_ipv4(ip)]

        pref_ip = next((ip for ip in ipv4_list if _ip_in_network(ip, pref_net)), "")
        chosen_ip = pref_ip or (ipv4_list[0] if ipv4_list else "")
        in_pref = bool(pref_ip)

        if mac not in all_local_mac_ips or (in_pref and not _ip_in_network(all_local_mac_ips[mac], pref_net)):
            all_local_mac_ips[mac] = chosen_ip

        if not wireless and is_up and in_pref:
            rank = 1
        elif not wireless and is_up and chosen_ip:
            rank = 2
        elif not wireless and in_pref:
            rank = 3
        elif not wireless and chosen_ip:
            rank = 4
        elif wireless and is_up and in_pref:
            rank = 5
        elif wireless and is_up and chosen_ip:
            rank = 6
        elif not wireless and is_up:
            rank = 7
        else:
            rank = 8

        candidates.append(
            {
                "rank": rank,
                "interface": ifname,
                "mac": mac,
                "ip": chosen_ip,
                "is_wireless": wireless,
                "in_preferred_subnet": in_pref,
                "operstate": operstate,
            }
        )

    if not candidates:
        raise RuntimeError(
            "Aktif veya geçerli MAC adresine sahip fiziksel ağ arayüzü bulunamadı.\n"
            "Ethernet kablosunun takılı olduğunu ve ağ arayüzünün çalıştığını kontrol edin."
        )

    candidates.sort(key=lambda c: (c["rank"], c["interface"]))
    best = dict(candidates[0])
    best.pop("rank", None)
    best["all_local_mac_ips"] = all_local_mac_ips
    return best


def get_local_network_info(preferred_subnet: str = DEFAULT_SUBNET) -> dict:
    """Yerel bilgisayarın hostname, aktif ağ arayüzü, MAC ve IP bilgilerini okur."""
    interfaces: list[dict] = []
    last_err = ""
    ip_bin = _resolve_system_tool("ip")

    try:
        res = _run_cmd([ip_bin, "-j", "addr", "show"], timeout=4.0)
        if res.returncode == 0 and res.stdout.strip():
            interfaces = parse_ip_addr_json(res.stdout)
        else:
            last_err = res.stderr.strip()
    except (OSError, subprocess.SubprocessError, ValueError, TypeError) as exc:
        last_err = str(exc)

    if not interfaces:
        try:
            res_txt = _run_cmd([ip_bin, "addr", "show"], timeout=4.0)
            if res_txt.returncode == 0 and res_txt.stdout.strip():
                interfaces = parse_ip_addr_text(res_txt.stdout)
            elif res_txt.stderr.strip():
                last_err = res_txt.stderr.strip()
        except FileNotFoundError as exc:
            raise RuntimeError(
                "`ip` komutu bulunamadı. Bu araç Pardus/Linux sistemlerde iproute2 paketi gerektirir."
            ) from exc
        except (OSError, subprocess.SubprocessError) as exc:
            last_err = str(exc)

    if not interfaces:
        raise RuntimeError(
            f"Ağ arayüzleri okunamadı. {last_err or 'ip addr show boş çıktı döndürdü.'}"
        )

    selected = select_best_interface(interfaces, preferred_subnet=preferred_subnet)
    selected["hostname"] = get_local_hostname()
    return selected


# ---------------------------------------------------------------------------
# Sistem Adı Değiştirme, /etc/hosts ve Veyon Servisi (pkexec)
# ---------------------------------------------------------------------------


def build_updated_hosts_content(
    content: str,
    old_names: list[str],
    new_hostname: str,
) -> str:
    """
    /etc/hosts içeriğinde eski bilgisayar adlarını yeni adla günceller.
    Yorumları ve `localhost` girdilerini korur; 127.0.1.1 satırı yoksa ekler.
    """
    old_lowers = {
        name.strip().lower()
        for name in old_names
        if isinstance(name, str) and name.strip() and name.strip().lower() != "localhost"
    }
    new_lower = new_hostname.strip().lower()
    lines = content.splitlines()
    out_lines: list[str] = []
    found_127_0_1_1 = False
    last_127_0_0_1_idx = -1

    for line in lines:
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            out_lines.append(line)
            continue

        code_part, sep, comment_part = line.partition("#")
        tokens = code_part.split()
        if not tokens:
            out_lines.append(line)
            continue

        ip_tok = tokens[0]
        host_toks = tokens[1:]
        suffix = f" #{comment_part}" if sep else ""

        if ip_tok == "127.0.1.1":
            found_127_0_1_1 = True
            updated_toks: list[str] = []
            replaced_any = False
            for tok in host_toks:
                tok_low = tok.lower()
                if tok_low == "localhost":
                    updated_toks.append(tok)
                elif tok_low in old_lowers or any(tok_low.startswith(f"{o}.") for o in old_lowers):
                    if new_lower not in [t.lower() for t in updated_toks]:
                        updated_toks.append(new_hostname)
                    replaced_any = True
                else:
                    updated_toks.append(tok)

            if not replaced_any:
                if new_lower not in [t.lower() for t in updated_toks]:
                    if updated_toks:
                        # Standart Debian/Pardus 127.0.1.1 satırındaki eski ana makine adını yenisiyle değiştir
                        updated_toks = [new_hostname]
                    else:
                        updated_toks = [new_hostname]

            out_lines.append(f"127.0.1.1\t{' '.join(updated_toks)}{suffix}")
            continue

        if ip_tok == "127.0.0.1":
            last_127_0_0_1_idx = len(out_lines)
            if old_lowers and host_toks:
                new_toks: list[str] = []
                changed = False
                for tok in host_toks:
                    tok_low = tok.lower()
                    if tok_low != "localhost" and (
                        tok_low in old_lowers or any(tok_low.startswith(f"{o}.") for o in old_lowers)
                    ):
                        if new_lower not in [t.lower() for t in new_toks]:
                            new_toks.append(new_hostname)
                        changed = True
                    else:
                        new_toks.append(tok)
                if changed:
                    out_lines.append(f"127.0.0.1\t{' '.join(new_toks)}{suffix}")
                    continue

        out_lines.append(line)

    if not found_127_0_1_1:
        new_entry = f"127.0.1.1\t{new_hostname}"
        if last_127_0_0_1_idx >= 0:
            out_lines.insert(last_127_0_0_1_idx + 1, new_entry)
        else:
            out_lines.append(new_entry)

    return "\n".join(out_lines) + "\n"


ROOT_RENAME_BASH_SCRIPT = r"""
export PATH="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
NEW_NAME="${1:-}"
TMP_HOSTS="${2:-}"

if ! printf '%s' "$NEW_NAME" | grep -Eq '^[a-zA-Z0-9]([a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?$'; then
    echo "RESULT:ERROR=Geçersiz bilgisayar adı parametresi."
    exit 1
fi

if [ -z "$TMP_HOSTS" ] || [ ! -f "$TMP_HOSTS" ]; then
    echo "RESULT:ERROR=Geçici /etc/hosts dosyası bulunamadı."
    exit 1
fi

if ! HN_ERR=$(hostnamectl set-hostname -- "$NEW_NAME" 2>&1); then
    echo "RESULT:HOSTNAME_OK=0"
    echo "RESULT:ERROR=hostnamectl başarısız oldu: ${HN_ERR}"
    exit 1
fi
echo "RESULT:HOSTNAME_OK=1"

if [ -f /etc/hosts ]; then
    if ! CP_BAK_ERR=$(cp -p /etc/hosts /etc/hosts.veyon_bak 2>&1); then
        echo "RESULT:HOSTS_OK=0"
        echo "RESULT:ERROR=/etc/hosts yedeklenemedi: ${CP_BAK_ERR}"
        exit 1
    fi
fi

if ! CP_ERR=$(cp "$TMP_HOSTS" /etc/hosts 2>&1) || ! CHMOD_ERR=$(chmod 0644 /etc/hosts 2>&1); then
    echo "RESULT:HOSTS_OK=0"
    echo "RESULT:ERROR=/etc/hosts güncellenemedi: ${CP_ERR:-$CHMOD_ERR}"
    exit 1
fi
echo "RESULT:HOSTS_OK=1"

UNIT_EXISTS=0
if systemctl cat veyon.service >/dev/null 2>&1; then
    UNIT_EXISTS=1
elif systemctl list-unit-files veyon.service 2>/dev/null | grep -q 'veyon\.service'; then
    UNIT_EXISTS=1
fi

if [ "$UNIT_EXISTS" -eq 0 ]; then
    echo "RESULT:VEYON_FOUND=0"
    echo "RESULT:VEYON_OK=0"
    echo "RESULT:VEYON_MSG=veyon.service sistemde kurulu görünmüyor; bilgisayar adı ve /etc/hosts güncellendi."
    exit 0
fi

echo "RESULT:VEYON_FOUND=1"
if ! EN_ERR=$(systemctl enable --now veyon 2>&1); then
    echo "RESULT:VEYON_OK=0"
    echo "RESULT:VEYON_MSG=veyon etkinleştirilemedi: ${EN_ERR}"
    exit 0
fi

if ! RES_ERR=$(systemctl restart veyon 2>&1); then
    echo "RESULT:VEYON_OK=0"
    echo "RESULT:VEYON_MSG=veyon yeniden başlatılamadı: ${RES_ERR}"
    exit 0
fi

ACT_STATE=$(systemctl is-active veyon 2>&1 || true)
if [ "$ACT_STATE" = "active" ]; then
    echo "RESULT:VEYON_OK=1"
    echo "RESULT:VEYON_MSG=veyon servisi etkinleştirildi ve aktif olarak yeniden başlatıldı."
else
    echo "RESULT:VEYON_OK=0"
    echo "RESULT:VEYON_MSG=veyon servisi aktif değil (durum: ${ACT_STATE:-bilinmiyor})."
fi
exit 0
"""


def parse_root_rename_output(stdout: str) -> dict | None:
    """Root bash yardımcısından gelen `RESULT:ANAHTAR=DEĞER` satırlarını ayrıştırır."""
    parsed: dict[str, str] = {}
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line.startswith("RESULT:") or "=" not in line:
            continue
        kv = line[len("RESULT:"):]
        key, val = kv.split("=", 1)
        parsed[key.strip().upper()] = val.strip()

    if not parsed:
        return None

    return {
        "hostname_ok": parsed.get("HOSTNAME_OK") == "1",
        "hosts_ok": parsed.get("HOSTS_OK") == "1",
        "veyon_found": parsed.get("VEYON_FOUND") == "1",
        "veyon_ok": parsed.get("VEYON_OK") == "1",
        "veyon_message": parsed.get("VEYON_MSG", ""),
        "error": parsed.get("ERROR", ""),
    }


def apply_system_rename(new_hostname: str, old_hostname: str = "") -> dict:
    """
    Tek bir `pkexec` çağrısıyla hostnamectl, /etc/hosts ve veyon servisini günceller.
    Hedef makinede Python kurulu olmasını gerektirmez (saf /bin/bash kullanır).
    """
    valid, err_msg = validate_hostname(new_hostname)
    if not valid:
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": err_msg,
        }

    pkexec_path = shutil.which("pkexec") or _resolve_system_tool("pkexec")
    if not pkexec_path or (pkexec_path == "pkexec" and not shutil.which("pkexec")):
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": (
                "`pkexec` aracı bulunamadı. Pardus'ta grafiksel yetki yükseltme için "
                "`policykit-1` / `pkexec` paketinin kurulu olduğundan emin olun."
            ),
        }

    bash_path = _resolve_system_tool("bash")
    if bash_path == "bash" and Path("/bin/bash").exists():
        bash_path = "/bin/bash"

    clean_new = new_hostname.strip()
    old_sys = get_local_hostname()
    hosts_path = Path("/etc/hosts")
    try:
        original_hosts = (
            hosts_path.read_text(encoding="utf-8")
            if hosts_path.exists()
            else "127.0.0.1\tlocalhost\n"
        )
    except OSError as exc:
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": f"/etc/hosts okunamadı: {exc}",
        }

    updated_hosts = build_updated_hosts_content(
        original_hosts,
        [old_sys, old_hostname],
        clean_new,
    )

    tmp_hosts_path = ""
    try:
        fd, tmp_hosts_path = tempfile.mkstemp(prefix="veyon_hosts_", suffix=".tmp")
        with os.fdopen(fd, "w", encoding="utf-8") as tf:
            tf.write(updated_hosts)
            tf.flush()
        os.chmod(tmp_hosts_path, 0o644)

        proc = subprocess.run(
            [
                pkexec_path,
                bash_path,
                "-c",
                ROOT_RENAME_BASH_SCRIPT,
                "veyon-rename",
                clean_new,
                tmp_hosts_path,
            ],
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
            env=_clean_subprocess_env(),
        )
    except subprocess.TimeoutExpired:
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": "Yetkilendirme veya sistem güncelleme işlemi zaman aşımına uğradı.",
        }
    except OSError as exc:
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": f"pkexec başlatılamadı: {exc}",
        }
    finally:
        if tmp_hosts_path:
            try:
                Path(tmp_hosts_path).unlink(missing_ok=True)
            except OSError:
                pass

    if proc.returncode == 126:
        return {
            "ok": False,
            "cancelled": True,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": "Yönetici yetkilendirmesi (pkexec) kullanıcı tarafından iptal edildi.",
        }

    payload = parse_root_rename_output(proc.stdout)

    if proc.returncode == 127 and payload is None:
        stderr_info = (proc.stderr or "").strip()
        extra_hint = ""
        low_err = stderr_info.lower()
        if "authentication agent" in low_err or "polkit" in low_err or not stderr_info:
            extra_hint = (
                "\nOturumda grafiksel Polkit kimlik doğrulama ajanı "
                "(ör. polkit-gnome / lxpolkit / mate-polkit) çalışıyor olmalıdır."
            )
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": (
                "Yönetici yetkilendirmesi başarısız oldu veya grafiksel polkit ajanı çalışmıyor."
                + extra_hint
                + (f"\nAyrıntı: {stderr_info}" if stderr_info else "")
            ),
        }

    if payload is None:
        detail = (proc.stderr or proc.stdout or "").strip()
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": False,
            "hosts_ok": False,
            "veyon_found": False,
            "veyon_ok": False,
            "message": (
                f"Sistem güncelleme betiği beklenmeyen bir yanıt verdi (kod {proc.returncode})."
                + (f"\nAyrıntı: {detail}" if detail else "")
            ),
        }

    hostname_ok = bool(payload.get("hostname_ok"))
    hosts_ok = bool(payload.get("hosts_ok"))
    veyon_found = bool(payload.get("veyon_found"))
    veyon_ok = bool(payload.get("veyon_ok"))
    err = str(payload.get("error", "")).strip()
    veyon_msg = str(payload.get("veyon_message", "")).strip()

    if not hostname_ok or not hosts_ok:
        return {
            "ok": False,
            "cancelled": False,
            "hostname_ok": hostname_ok,
            "hosts_ok": hosts_ok,
            "veyon_found": veyon_found,
            "veyon_ok": veyon_ok,
            "message": err or "Bilgisayar adı veya /etc/hosts güncellenemedi.",
        }

    if veyon_ok:
        msg = (
            f"Bilgisayar adı '{clean_new}' olarak ayarlandı, /etc/hosts güncellendi "
            "ve Veyon servisi etkinleştirilip yeniden başlatıldı."
        )
    else:
        msg = (
            f"Bilgisayar adı '{clean_new}' olarak ayarlandı ve /etc/hosts güncellendi.\n"
            f"Ancak Veyon servisi adımında uyarı oluştu: {veyon_msg}"
        )

    return {
        "ok": True,
        "cancelled": False,
        "hostname_ok": hostname_ok,
        "hosts_ok": hosts_ok,
        "veyon_found": veyon_found,
        "veyon_ok": veyon_ok,
        "veyon_message": veyon_msg,
        "old_system_hostname": old_sys,
        "message": msg,
    }


# ---------------------------------------------------------------------------
# Ağ Taraması ve ARP / Komşu Tablosu ile IP Güncelleme
# ---------------------------------------------------------------------------


_IGNORED_NEIGH_STATES = {"FAILED", "INCOMPLETE", "NONE"}


def parse_ip_neigh_json(raw_json: str) -> list[dict]:
    """`ip -j neigh show` çıktısını IPv4 + geçerli MAC listesine dönüştürür."""
    data = json.loads(raw_json)
    if not isinstance(data, list):
        return []
    entries: list[dict] = []
    for item in data:
        if not isinstance(item, dict):
            continue
        ip_str = str(item.get("dst", "")).strip()
        if not _is_usable_ipv4(ip_str):
            continue
        mac = normalize_mac(str(item.get("lladdr", "")))
        if not mac:
            continue
        raw_states = item.get("state", [])
        if isinstance(raw_states, str):
            states = {raw_states.strip().upper()}
        elif isinstance(raw_states, list):
            states = {str(s).strip().upper() for s in raw_states if str(s).strip()}
        else:
            states = set()
        if not states or (states & _IGNORED_NEIGH_STATES):
            continue
        entries.append(
            {
                "ip": ip_str,
                "mac": mac,
                "states": states,
                "dev": str(item.get("dev", "")).strip(),
            }
        )
    return entries


def parse_ip_neigh_text(raw_text: str) -> list[dict]:
    """`ip neigh show` düz metin çıktısını yedek olarak ayrıştırır."""
    entries: list[dict] = []
    line_re = re.compile(
        r"^(\d+\.\d+\.\d+\.\d+)\s+dev\s+(\S+)\s+lladdr\s+([0-9A-Fa-f:]{17})\s+(.*)$"
    )
    for line in raw_text.splitlines():
        m = line_re.match(line.strip())
        if not m:
            continue
        ip_str = m.group(1).strip()
        dev = m.group(2).strip()
        mac = normalize_mac(m.group(3))
        if not _is_usable_ipv4(ip_str) or not mac:
            continue
        tail_tokens = m.group(4).upper().split()
        # Son durum belirteçlerini al (ör. REACHABLE, STALE, DELAY, PROBE, PERMANENT)
        known_states = {"REACHABLE", "STALE", "DELAY", "PROBE", "PERMANENT", "NOARP", "FAILED", "INCOMPLETE", "NONE"}
        states = {tok for tok in tail_tokens if tok in known_states}
        if not states or (states & _IGNORED_NEIGH_STATES):
            continue
        entries.append({"ip": ip_str, "mac": mac, "states": states, "dev": dev})
    return entries


def _read_neighbor_table(ip_filter: str | None = None) -> list[dict]:
    ip_bin = _resolve_system_tool("ip")
    cmd_json = [ip_bin, "-j", "neigh", "show"]
    cmd_txt = [ip_bin, "neigh", "show"]
    if ip_filter:
        cmd_json.append(ip_filter)
        cmd_txt.append(ip_filter)

    try:
        res = _run_cmd(cmd_json, timeout=4.0)
        if res.returncode == 0 and res.stdout.strip():
            return parse_ip_neigh_json(res.stdout)
    except (OSError, subprocess.SubprocessError, ValueError, TypeError):
        pass

    try:
        res_txt = _run_cmd(cmd_txt, timeout=4.0)
        if res_txt.returncode == 0 and res_txt.stdout.strip():
            return parse_ip_neigh_text(res_txt.stdout)
    except (OSError, subprocess.SubprocessError):
        pass

    return []


def _ping_once(ip_str: str) -> bool:
    """Tek bir ICMP ping paketi gönderir (Linux ping -c 1 -W 1)."""
    try:
        res = subprocess.run(
            [_resolve_system_tool("ping"), "-c", "1", "-W", "1", ip_str],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=2.5,
            check=False,
            env=_clean_subprocess_env(),
        )
        return res.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def probe_tcp_port(ip: str, port: int = VEYON_PROBE_PORT, timeout: float = 0.4) -> bool:
    """
    ICMP kapalıysa cihazın ağda canlı olup olmadığını TCP RST/ACK ile doğrular.
    Hem bağlantı kurulması hem ConnectionRefusedError cihazın çevrimiçi olduğunu gösterir.
    """
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.settimeout(timeout)
    try:
        sock.connect((ip, port))
        return True
    except ConnectionRefusedError:
        return True
    except OSError:
        return False
    finally:
        try:
            sock.close()
        except OSError:
            pass


def scan_subnet_and_update_ips(
    computers: list[dict],
    subnet_str: str,
    progress_cb=None,
) -> dict:
    """
    Hedef alt ağı paralel ping ile tarar, ARP/komşu tablosunu okur, yerel PC'yi ekler,
    STALE kayıtları doğrular ve MAC bazlı IP değişikliklerini raporlar.
    """
    net, err = validate_subnet(subnet_str)
    if net is None:
        raise ValueError(err)

    hosts = [str(ip) for ip in net.hosts()]
    total_hosts = len(hosts)
    ping_responded_ips: set[str] = set()

    if total_hosts > 0:
        done = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(SCAN_WORKERS, total_hosts)) as executor:
            future_map = {executor.submit(_ping_once, ip): ip for ip in hosts}
            for future in concurrent.futures.as_completed(future_map):
                ip = future_map[future]
                try:
                    if future.result():
                        ping_responded_ips.add(ip)
                except Exception:
                    pass
                done += 1
                if progress_cb is not None and (done % 10 == 0 or done == total_hosts):
                    progress_cb(done, total_hosts)

    neigh_entries = _read_neighbor_table()
    active_mac_to_ip: dict[str, str] = {}
    stale_mac_to_ip: dict[str, str] = {}

    def _prefer_ip(mapping: dict[str, str], mac: str, candidate_ip: str) -> None:
        existing = mapping.get(mac)
        if not existing:
            mapping[mac] = candidate_ip
        elif _ip_in_network(candidate_ip, net) and not _ip_in_network(existing, net):
            mapping[mac] = candidate_ip

    for entry in neigh_entries:
        mac = entry["mac"]
        ip_str = entry["ip"]
        states = entry["states"]
        if ip_str in ping_responded_ips or ("REACHABLE" in states) or ("PERMANENT" in states):
            _prefer_ip(active_mac_to_ip, mac, ip_str)
        elif states & {"STALE", "DELAY", "PROBE", "NOARP"}:
            _prefer_ip(stale_mac_to_ip, mac, ip_str)

    # Programın çalıştığı yerel PC kendi ARP tablosunda yer almadığından ayrıca eklenir
    try:
        local_info = get_local_network_info(preferred_subnet=str(net))
        for mac, ip_str in local_info.get("all_local_mac_ips", {}).items():
            if ip_str:
                _prefer_ip(active_mac_to_ip, mac, ip_str)
    except Exception:
        pass

    # STALE/DELAY durumundaki kayıtlı makineler için gerçek çevrimiçi doğrulaması yap
    for comp in computers:
        mac = normalize_mac(str(comp.get("mac", "")))
        if not mac or mac in active_mac_to_ip:
            continue
        candidate_ip = stale_mac_to_ip.get(mac, "")
        if not candidate_ip:
            continue
        if _ping_once(candidate_ip) or probe_tcp_port(candidate_ip):
            _prefer_ip(active_mac_to_ip, mac, candidate_ip)
            continue
        refreshed = _read_neighbor_table(candidate_ip)
        for item in refreshed:
            if item["mac"] == mac and ("REACHABLE" in item["states"] or "PERMANENT" in item["states"]):
                _prefer_ip(active_mac_to_ip, mac, item["ip"])
                break

    # Taranan alt ağ dışında eski IP'ye sahip kayıtlar için doğrudan tekil yoklama yap
    for comp in computers:
        mac = normalize_mac(str(comp.get("mac", "")))
        old_ip = str(comp.get("ip", "")).strip()
        if not mac or mac in active_mac_to_ip or not _is_usable_ipv4(old_ip):
            continue
        if _ip_in_network(old_ip, net):
            continue
        alive = _ping_once(old_ip) or probe_tcp_port(old_ip)
        for item in _read_neighbor_table(old_ip):
            if item["mac"] == mac and (alive or "REACHABLE" in item["states"]):
                _prefer_ip(active_mac_to_ip, mac, item["ip"])
                break

    timestamp = now_str()
    updated_computers = copy.deepcopy(computers)
    changes: list[dict] = []
    online_count = 0
    offline_count = 0

    for comp in updated_computers:
        mac = normalize_mac(str(comp.get("mac", "")))
        old_ip = str(comp.get("ip", "")).strip()
        new_ip = active_mac_to_ip.get(mac, "")
        if new_ip:
            comp["status"] = "Çevrimiçi"
            comp["last_updated"] = timestamp
            online_count += 1
            if new_ip != old_ip:
                changes.append(
                    {
                        "hostname": comp.get("hostname", "bilinmiyor"),
                        "mac": mac,
                        "old_ip": old_ip or "(yok)",
                        "new_ip": new_ip,
                    }
                )
                comp["ip"] = new_ip
        else:
            comp["status"] = "Çevrimdışı"
            comp["last_updated"] = timestamp
            offline_count += 1

    return {
        "computers": updated_computers,
        "changes": changes,
        "online_count": online_count,
        "offline_count": offline_count,
        "total": len(updated_computers),
        "subnet": str(net),
    }


# ---------------------------------------------------------------------------
# Tkinter Masaüstü Arayüzü
# ---------------------------------------------------------------------------


class VeyonLabApp:
    """Pardus Veyon laboratuvar bilgisayar yönetimi grafik arayüzü."""

    def __init__(self, root: tk.Tk, data_file: Path | None = None) -> None:
        self.root = root
        self.data_file = data_file if data_file is not None else get_data_file()
        self.root.title("Pardus Laboratuvar - Veyon Kurulum ve IP Takip Yardımcısı")
        self.root.geometry("980x640")
        self.root.minsize(820, 540)

        self._busy = False
        self._needs_corrupt_backup = False
        self._changed_macs: set[str] = set()
        self._sort_reverse: dict[str, bool] = {}

        # Açılışta yalnızca mevcut JSON dosyası okunur; ağ/sistem komutu çalıştırılmaz.
        self.data, load_warning, self._needs_corrupt_backup = load_data(self.data_file)

        self.subnet_var = tk.StringVar(value=self.data.get("subnet", DEFAULT_SUBNET))
        self.new_hostname_var = tk.StringVar()
        self.status_var = tk.StringVar(value="Hazır. İşlemler yalnızca butonlara basıldığında çalışır.")

        self._build_ui()
        self._refresh_table()

        if load_warning:
            self._log(f"UYARI: {load_warning}")
            self.root.after_idle(lambda: messagebox.showwarning("Kayıt Dosyası Uyarısı", load_warning))
        else:
            count = len(self.data.get("computers", []))
            self._log(f"Program başlatıldı. Yüklü kayıt sayısı: {count} ({self.data_file}).")

    def _build_ui(self) -> None:
        main_frame = ttk.Frame(self.root, padding=10)
        main_frame.pack(fill=tk.BOTH, expand=True)

        # Üst çubuk: Başlık, Hedef Ağ ve Kayıt Dosyası
        top_frame = ttk.Frame(main_frame)
        top_frame.pack(fill=tk.X, pady=(0, 8))

        ttk.Label(
            top_frame,
            text="Okul Bilgisayar Laboratuvarı Yönetimi",
            font=("TkDefaultFont", 12, "bold"),
        ).pack(side=tk.LEFT)

        right_top = ttk.Frame(top_frame)
        right_top.pack(side=tk.RIGHT)

        ttk.Label(right_top, text="Hedef Ağ:").pack(side=tk.LEFT, padx=(0, 4))
        self.subnet_entry = ttk.Entry(right_top, textvariable=self.subnet_var, width=18)
        self.subnet_entry.pack(side=tk.LEFT, padx=(0, 12))

        ttk.Label(
            right_top,
            text=f"Kayıt: {self.data_file.name}",
            foreground="#555555",
        ).pack(side=tk.LEFT)

        # Orta bölüm: Kayıtlı Bilgisayarlar Tablosu
        table_frame = ttk.LabelFrame(main_frame, text="Kayıtlı Bilgisayarlar", padding=6)
        table_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 8))

        columns = ("hostname", "mac", "ip", "status", "last_updated")
        self.tree = ttk.Treeview(
            table_frame,
            columns=columns,
            show="headings",
            selectmode="browse",
        )
        headers = {
            "hostname": ("Bilgisayar Adı", 170),
            "mac": ("MAC Adresi", 160),
            "ip": ("IP Adresi", 135),
            "status": ("Durum", 110),
            "last_updated": ("Son Güncelleme", 170),
        }
        for col, (text, width) in headers.items():
            self.tree.heading(col, text=text, command=lambda c=col: self._sort_by_column(c))
            anchor = tk.CENTER if col in ("mac", "ip", "status", "last_updated") else tk.W
            self.tree.column(col, width=width, minwidth=90, anchor=anchor)

        self.tree.tag_configure("online", background="#EAF7EE", foreground="#145A32")
        self.tree.tag_configure("offline", background="#FDEDEC", foreground="#78281F")
        self.tree.tag_configure("changed", background="#FEF5E7", foreground="#7D6608")
        self.tree.tag_configure("unknown", background="#FFFFFF", foreground="#2C3E50")

        yscroll = ttk.Scrollbar(table_frame, orient=tk.VERTICAL, command=self.tree.yview)
        self.tree.configure(yscrollcommand=yscroll.set)
        self.tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        yscroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.tree.bind("<<TreeviewSelect>>", self._on_tree_select)

        # İşlem Butonları ve Ad Değiştirme Alanı
        controls_frame = ttk.LabelFrame(main_frame, text="İşlemler", padding=8)
        controls_frame.pack(fill=tk.X, pady=(0, 8))

        row1 = ttk.Frame(controls_frame)
        row1.pack(fill=tk.X, pady=(0, 8))

        self.btn_add = ttk.Button(
            row1,
            text="Kayıt Ekle (Bu PC'yi Ekle)",
            command=self.on_add_record,
        )
        self.btn_add.pack(side=tk.LEFT, padx=(0, 8))

        self.btn_update_ips = ttk.Button(
            row1,
            text="IP Güncelle (Ağı Tara)",
            command=self.on_update_ips,
        )
        self.btn_update_ips.pack(side=tk.LEFT, padx=(0, 8))

        self.btn_delete = ttk.Button(
            row1,
            text="Seçili Kaydı Sil",
            command=self.on_delete_record,
        )
        self.btn_delete.pack(side=tk.RIGHT)

        row2 = ttk.Frame(controls_frame)
        row2.pack(fill=tk.X)

        ttk.Label(row2, text="Yeni Bilgisayar Adı:").pack(side=tk.LEFT, padx=(0, 6))
        self.hostname_entry = ttk.Entry(row2, textvariable=self.new_hostname_var, width=28)
        self.hostname_entry.pack(side=tk.LEFT, padx=(0, 8))

        self.btn_rename = ttk.Button(
            row2,
            text="Ad Değiştir ve Sistemi Güncelle",
            command=self.on_rename_and_update,
        )
        self.btn_rename.pack(side=tk.LEFT)

        ttk.Label(
            row2,
            text="(Seçili kayda göre bu PC'de hostnamectl, /etc/hosts ve veyon güncellenir)",
            foreground="#555555",
        ).pack(side=tk.LEFT, padx=(10, 0))

        # Alt bölüm: İşlem Günlüğü ve Durum Çubuğu
        log_frame = ttk.LabelFrame(main_frame, text="İşlem Günlüğü", padding=6)
        log_frame.pack(fill=tk.BOTH, expand=False, pady=(0, 6))

        self.log_text = scrolledtext.ScrolledText(
            log_frame,
            height=7,
            state=tk.DISABLED,
            wrap=tk.WORD,
            font=("TkFixedFont", 9),
        )
        self.log_text.pack(fill=tk.BOTH, expand=True)

        status_frame = ttk.Frame(main_frame)
        status_frame.pack(fill=tk.X)

        ttk.Label(status_frame, textvariable=self.status_var).pack(side=tk.LEFT)
        self.progress = ttk.Progressbar(status_frame, mode="determinate", length=180)
        self.progress.pack(side=tk.RIGHT)

        self._action_widgets = [
            self.btn_add,
            self.btn_update_ips,
            self.btn_delete,
            self.btn_rename,
            self.subnet_entry,
            self.hostname_entry,
        ]

    # -----------------------------------------------------------------------
    # Arayüz Yardımcıları
    # -----------------------------------------------------------------------

    def _log(self, msg: str) -> None:
        stamp = datetime.now().strftime("%H:%M:%S")
        self.log_text.configure(state=tk.NORMAL)
        self.log_text.insert(tk.END, f"[{stamp}] {msg}\n")
        self.log_text.see(tk.END)
        self.log_text.configure(state=tk.DISABLED)

    def _set_busy(self, busy: bool, status_text: str = "", indeterminate: bool = False) -> None:
        self._busy = busy
        state = tk.DISABLED if busy else tk.NORMAL
        for widget in self._action_widgets:
            widget.configure(state=state)
        if status_text:
            self.status_var.set(status_text)
        if busy:
            self.progress.configure(mode="indeterminate" if indeterminate else "determinate")
            if indeterminate:
                self.progress.start(12)
            else:
                self.progress["value"] = 0
        else:
            self.progress.stop()
            self.progress.configure(mode="determinate")
            self.progress["value"] = 0

    def _refresh_table(self, select_mac: str = "") -> None:
        for item_id in self.tree.get_children():
            self.tree.delete(item_id)

        target_iid = ""
        for idx, comp in enumerate(self.data.get("computers", [])):
            mac = comp.get("mac", "")
            status = comp.get("status", "Bilinmiyor")
            if mac in self._changed_macs:
                tag = "changed"
            elif status == "Çevrimiçi":
                tag = "online"
            elif status == "Çevrimdışı":
                tag = "offline"
            else:
                tag = "unknown"

            iid = mac or f"row-{idx}"
            self.tree.insert(
                "",
                tk.END,
                iid=iid,
                values=(
                    comp.get("hostname", ""),
                    mac,
                    comp.get("ip", ""),
                    status,
                    comp.get("last_updated", ""),
                ),
                tags=(tag,),
            )
            if select_mac and mac == select_mac:
                target_iid = iid

        if target_iid:
            self.tree.selection_set(target_iid)
            self.tree.see(target_iid)

    def _on_tree_select(self, _event=None) -> None:
        comp = self._get_selected_computer()
        if comp is not None:
            self.new_hostname_var.set(comp.get("hostname", ""))

    def _get_selected_computer(self) -> dict | None:
        sel = self.tree.selection()
        if not sel:
            return None
        mac = sel[0]
        for comp in self.data.get("computers", []):
            if comp.get("mac") == mac:
                return comp
        return None

    def _sort_by_column(self, col: str) -> None:
        rev = self._sort_reverse.get(col, False)
        if col == "ip":
            def sort_key(rec: dict):
                try:
                    return (0, int(ipaddress.IPv4Address(rec.get("ip", ""))))
                except ValueError:
                    return (1, 0)
        else:
            def sort_key(rec: dict):
                return str(rec.get(col, "")).lower()

        self.data["computers"].sort(key=sort_key, reverse=rev)
        self._sort_reverse[col] = not rev
        selected = self._get_selected_computer()
        self._refresh_table(select_mac=selected["mac"] if selected else "")

    def _persist_data(self) -> bool:
        try:
            backup = save_data(
                self.data_file,
                self.data,
                backup_corrupt=self._needs_corrupt_backup,
            )
            self._needs_corrupt_backup = False
            if backup is not None:
                self._log(f"Bozuk dosya yedeklendi: {backup.name}")
            return True
        except OSError as exc:
            self._log(f"HATA: Kayıt dosyası yazılamadı: {exc}")
            messagebox.showerror(
                "Kayıt Hatası",
                f"Kayıt dosyası yazılamadı ({self.data_file}):\n{exc}",
            )
            return False

    # -----------------------------------------------------------------------
    # Buton 1: Kayıt Ekle
    # -----------------------------------------------------------------------

    def on_add_record(self) -> None:
        if self._busy:
            return
        subnet_str = self.subnet_var.get().strip() or DEFAULT_SUBNET
        net, err = validate_subnet(subnet_str)
        if net is None:
            messagebox.showwarning("Geçersiz Ağ", err)
            return

        self._set_busy(True, "Yerel bilgisayar ağ bilgileri okunuyor...", indeterminate=True)

        def worker() -> None:
            try:
                info = get_local_network_info(preferred_subnet=str(net))
                self.root.after(0, lambda: self._finish_add_record(info, str(net), None))
            except Exception as exc:
                self.root.after(0, lambda: self._finish_add_record(None, str(net), exc))

        threading.Thread(target=worker, daemon=True).start()

    def _finish_add_record(
        self,
        info: dict | None,
        subnet_str: str,
        error: Exception | None,
    ) -> None:
        self._set_busy(False, "Hazır.")
        if error is not None or info is None:
            msg = str(error) if error else "Yerel ağ bilgileri okunamadı."
            self._log(f"HATA (Kayıt Ekle): {msg}")
            messagebox.showerror("Kayıt Eklenemedi", msg)
            return

        hostname = info["hostname"]
        mac = info["mac"]
        ip = info["ip"]
        iface = info["interface"]
        is_wireless = info["is_wireless"]
        in_pref = info["in_preferred_subnet"]

        notes: list[str] = []
        if is_wireless:
            notes.append(
                f"Kablolu aktif arayüz bulunamadığı için kablosuz arayüz ({iface}) kullanıldı."
            )
        if not ip:
            notes.append(f"'{iface}' arayüzünde geçerli bir IPv4 adresi bulunamadı.")
        elif not in_pref:
            notes.append(f"Alınan IP ({ip}) hedef alt ağ ({subnet_str}) dışında.")

        for note in notes:
            self._log(f"BİLGİ: {note}")

        self.data["subnet"] = subnet_str
        existing = next(
            (c for c in self.data["computers"] if c.get("mac") == mac),
            None,
        )
        status_label = "Çevrimiçi" if ip else "Bilinmiyor"
        stamp = now_str()

        if existing is not None:
            answer = messagebox.askyesno(
                "Aynı MAC Adresi Zaten Kayıtlı",
                f"Bu MAC adresi ({mac}) listede zaten mevcut:\n\n"
                f"• Mevcut Kayıt: {existing.get('hostname')} | IP: {existing.get('ip') or '(yok)'}\n"
                f"• Okunan Bilgi: {hostname} | IP: {ip or '(yok)'} ({iface})\n\n"
                "Mevcut kayıt bu güncel bilgilerle güncellensin mi?",
            )
            if not answer:
                self._log(f"Mükerrer MAC ({mac}) için kullanıcı güncellemeyi iptal etti.")
                self.status_var.set("Kayıt değiştirilmedi.")
                return

            existing["hostname"] = hostname
            existing["ip"] = ip
            existing["interface"] = iface
            existing["status"] = status_label
            existing["last_updated"] = stamp
            action_text = "güncellendi"
        else:
            self.data["computers"].append(
                {
                    "hostname": hostname,
                    "mac": mac,
                    "ip": ip,
                    "interface": iface,
                    "status": status_label,
                    "last_updated": stamp,
                }
            )
            action_text = "eklendi"

        self._changed_macs.discard(mac)
        if not self._persist_data():
            return

        self._refresh_table(select_mac=mac)
        self.new_hostname_var.set(hostname)
        summary = f"Kayıt {action_text}: {hostname} ({mac}) - IP: {ip or '(yok)'} [{iface}]"
        self._log(summary)
        self.status_var.set(summary)
        extra = ("\n\nNot:\n• " + "\n• ".join(notes)) if notes else ""
        messagebox.showinfo("Kayıt Başarılı", f"{summary}{extra}")

    # -----------------------------------------------------------------------
    # Buton 2: Ad Değiştir ve Sistemi Güncelle
    # -----------------------------------------------------------------------

    def on_rename_and_update(self) -> None:
        if self._busy:
            return

        selected = self._get_selected_computer()
        if selected is None:
            messagebox.showwarning(
                "Seçim Gerekli",
                "Lütfen önce tablodan adını değiştirmek istediğiniz bilgisayarı seçin.",
            )
            return

        new_name = self.new_hostname_var.get().strip()
        valid, err_msg = validate_hostname(new_name)
        if not valid:
            messagebox.showwarning("Geçersiz Bilgisayar Adı", err_msg)
            self.hostname_entry.focus_set()
            return

        selected_mac = selected["mac"]
        old_name = selected.get("hostname", "")

        # Yanlış PC koruması: seçili kaydın MAC'i bu makineye ait mi kontrol et
        local_macs: set[str] = set()
        local_detect_err = ""
        try:
            local_info = get_local_network_info(preferred_subnet=self.subnet_var.get().strip() or DEFAULT_SUBNET)
            local_macs = set(local_info.get("all_local_mac_ips", {}).keys())
        except Exception as exc:
            local_detect_err = str(exc)

        mac_matched = selected_mac in local_macs
        if not mac_matched:
            local_list_str = ", ".join(sorted(local_macs)) if local_macs else (local_detect_err or "tespit edilemedi")
            warn_text = (
                "DİKKAT: MAC Adresi Uyuşmazlığı!\n\n"
                f"Seçtiğiniz kayıt '{old_name}' ({selected_mac}) bu bilgisayarın ağ "
                "kartı MAC adresleriyle eşleşmiyor.\n"
                f"• Bu bilgisayarın MAC adresleri: {local_list_str}\n\n"
                "Devam ederseniz `hostnamectl`, `/etc/hosts` ve `veyon` servisi "
                "şu an programı çalıştırdığınız BU BİLGİSAYARDA değiştirilecektir!\n\n"
                f"Yine de bu bilgisayarın adını '{new_name}' olarak değiştirmek istiyor musunuz?"
            )
            if not messagebox.askyesno("Yanlış Bilgisayar Uyarısı", warn_text, icon="warning"):
                self._log(
                    f"MAC uyuşmazlığı nedeniyle '{old_name}' ({selected_mac}) ad değiştirme iptal edildi."
                )
                return

        self._set_busy(
            True,
            "Yetki bekleniyor ve sistem güncelleniyor (pkexec)...",
            indeterminate=True,
        )

        def worker() -> None:
            res = apply_system_rename(new_hostname=new_name, old_hostname=old_name)
            fresh_local_ip = ""
            if res.get("hostname_ok") and mac_matched:
                try:
                    fresh = get_local_network_info(preferred_subnet=self.subnet_var.get().strip() or DEFAULT_SUBNET)
                    fresh_local_ip = fresh.get("all_local_mac_ips", {}).get(selected_mac, "") or fresh.get("ip", "")
                except Exception:
                    fresh_local_ip = ""
            self.root.after(
                0,
                lambda: self._finish_rename(selected_mac, new_name, mac_matched, fresh_local_ip, res),
            )

        threading.Thread(target=worker, daemon=True).start()

    def _finish_rename(
        self,
        selected_mac: str,
        new_name: str,
        mac_matched: bool,
        fresh_local_ip: str,
        res: dict,
    ) -> None:
        self._set_busy(False, "Hazır.")
        msg = res.get("message", "")

        if not res.get("hostname_ok") or not res.get("hosts_ok"):
            if res.get("cancelled"):
                self._log(f"İPTAL: {msg}")
                messagebox.showinfo("İşlem İptal Edildi", msg)
            else:
                self._log(f"HATA (Ad Değiştir): {msg}")
                messagebox.showerror("Sistem Güncelleme Hatası", msg)
            return

        # Hostname ve /etc/hosts güncellendi -> JSON kaydını güncelle
        target = next((c for c in self.data["computers"] if c.get("mac") == selected_mac), None)
        if target is not None:
            target["hostname"] = new_name
            if mac_matched and fresh_local_ip:
                target["ip"] = fresh_local_ip
                target["status"] = "Çevrimiçi"
            target["last_updated"] = now_str()

        if not self._persist_data():
            return

        self._refresh_table(select_mac=selected_mac)
        self._log(msg)
        self.status_var.set(f"Bilgisayar adı '{new_name}' olarak güncellendi.")

        if res.get("veyon_ok"):
            messagebox.showinfo("İşlem Tamamlandı", msg)
        else:
            messagebox.showwarning("Kısmi Başarı (Veyon Uyarısı)", msg)

    # -----------------------------------------------------------------------
    # Buton 3: IP Güncelle
    # -----------------------------------------------------------------------

    def on_update_ips(self) -> None:
        if self._busy:
            return

        computers = self.data.get("computers", [])
        if not computers:
            messagebox.showinfo(
                "Liste Boş",
                "Kontrol edilecek kayıtlı bilgisayar yok. Önce 'Kayıt Ekle' ile bilgisayar ekleyin.",
            )
            return

        subnet_str = self.subnet_var.get().strip() or DEFAULT_SUBNET
        net, err = validate_subnet(subnet_str)
        if net is None:
            messagebox.showwarning("Geçersiz Ağ", err)
            return

        self.data["subnet"] = str(net)
        snapshot = copy.deepcopy(computers)
        self._set_busy(True, f"{net} ağı taranıyor...", indeterminate=False)
        self._log(f"{net} alt ağında IP ve çevrimiçi durumu kontrolü başlatıldı...")

        def progress_cb(done: int, total: int) -> None:
            def _update() -> None:
                if total > 0:
                    self.progress["maximum"] = total
                    self.progress["value"] = done
                    self.status_var.set(f"Ağ taranıyor: {done}/{total} IP yoklandı...")

            self.root.after(0, _update)

        def worker() -> None:
            try:
                result = scan_subnet_and_update_ips(snapshot, str(net), progress_cb=progress_cb)
                self.root.after(0, lambda: self._finish_update_ips(result, None))
            except Exception as exc:
                self.root.after(0, lambda: self._finish_update_ips(None, exc))

        threading.Thread(target=worker, daemon=True).start()

    def _finish_update_ips(self, result: dict | None, error: Exception | None) -> None:
        self._set_busy(False, "Hazır.")
        if error is not None or result is None:
            msg = str(error) if error else "Ağ taraması sırasında bilinmeyen hata oluştu."
            self._log(f"HATA (IP Güncelle): {msg}")
            messagebox.showerror("IP Güncelleme Hatası", msg)
            return

        self.data["computers"] = result["computers"]
        self.data["subnet"] = result["subnet"]
        changes: list[dict] = result["changes"]
        self._changed_macs = {ch["mac"] for ch in changes}

        if not self._persist_data():
            return

        self._refresh_table()

        summary_header = (
            f"Tarama tamamlandı ({result['subnet']}): "
            f"{result['online_count']} Çevrimiçi, "
            f"{result['offline_count']} Çevrimdışı, "
            f"{len(changes)} IP değişikliği."
        )
        self._log(summary_header)
        self.status_var.set(summary_header)

        if changes:
            change_lines = [
                f"• {ch['hostname']} ({ch['mac']}): {ch['old_ip']} -> {ch['new_ip']}"
                for ch in changes
            ]
            for line in change_lines:
                self._log(f"IP DEĞİŞTİ: {line}")
            messagebox.showinfo(
                "IP Güncelleme Raporu",
                f"{summary_header}\n\nIP Adresi Değişen Bilgisayarlar:\n" + "\n".join(change_lines),
            )
        else:
            messagebox.showinfo(
                "IP Güncelleme Raporu",
                f"{summary_header}\n\nHerhangi bir bilgisayarda IP değişikliği tespit edilmedi.",
            )

    # -----------------------------------------------------------------------
    # Buton 4: Seçili Kaydı Sil
    # -----------------------------------------------------------------------

    def on_delete_record(self) -> None:
        if self._busy:
            return
        selected = self._get_selected_computer()
        if selected is None:
            messagebox.showwarning(
                "Seçim Gerekli",
                "Lütfen silmek istediğiniz bilgisayar kaydını tablodan seçin.",
            )
            return

        hostname = selected.get("hostname", "")
        mac = selected.get("mac", "")
        ip = selected.get("ip", "") or "(yok)"
        if not messagebox.askyesno(
            "Kaydı Sil",
            f"Aşağıdaki kayıt listeden silinsin mi?\n\n"
            f"Bilgisayar Adı: {hostname}\nMAC: {mac}\nIP: {ip}\n\n"
            "(Bu işlem yalnızca kayıt dosyasından siler, sistem ayarlarını değiştirmez.)",
        ):
            return

        self.data["computers"] = [c for c in self.data["computers"] if c.get("mac") != mac]
        self._changed_macs.discard(mac)
        if not self._persist_data():
            return

        self.new_hostname_var.set("")
        self._refresh_table()
        msg = f"Kayıt silindi: {hostname} ({mac})"
        self._log(msg)
        self.status_var.set(msg)


def main() -> int:
    """Uygulama giriş noktası."""
    if not TK_AVAILABLE or tk is None:
        print(
            "HATA: Python Tkinter modülü (python3-tk) bulunamadı.\n"
            "Pardus'ta kurmak için terminalde şu komutu çalıştırın:\n"
            "  sudo apt update && sudo apt install -y python3-tk\n"
            f"Ayrıntı: {TK_IMPORT_ERROR}",
            file=sys.stderr,
        )
        return 1

    root = tk.Tk()
    VeyonLabApp(root, data_file=get_data_file())
    root.mainloop()
    return 0


if __name__ == "__main__":
    sys.exit(main())
