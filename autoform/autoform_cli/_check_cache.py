"""Verified content-addressed cache for pure AutoformBot subcomputations (OFF by default).

Activates only when ``ATLAS_GRAPH_CACHE=1`` and ``ATLAS_GRAPH_CACHE_DIR`` names
a safe absolute directory with no symlinks. ``sqlite3`` is imported lazily inside
:meth:`CheckCache._open` so cache-OFF invocations (and Python builds without
``_sqlite3``) incur zero SQLite dependency.

Safe-path contract (single fail-closed rule):
- Every entry on ``sys.path`` and ``PYTHONPATH`` must be a covered root: either
  Python stdlib, an absent path (explicitly recorded as absent in the key), or
  a directory/archive whose files are hashed in full into ``env_key`` in
  precedence order.
- Any unhashed import root — in particular an empty ``""`` entry (CWD), the
  current working directory (when not the package root itself), or the
  repository root — disables the cache for the entire run (zero lookups, zero
  writes). Invoke with Python's standard safe-path mode (``python -P`` or
  ``PYTHONSAFEPATH=1``) so ``""`` is omitted from ``sys.path`` identically for
  both cache-OFF and cache-ON runs.
- Keyed on Python binary bytes, effective runtime limits and flags
  (``sys.get_int_max_str_digits()``, ``sys.getrecursionlimit()``, ``sys.flags``,
  ``sys.warnoptions``, ``warnings.filters``, encodings, locale), all installed
  distributions, all covered ``sys.path`` / ``PYTHONPATH`` trees and zip
  archives, the full effective process environment, POSIX signal dispositions,
  toolchain/Lake pins, and ``autoform_cli`` sources.
- Memory and disk growth are bounded by targeted batched lookups (``get_many``),
  true LRU ``last_used`` updates on hit, per-namespace row caps, and per-namespace
  ``env_key`` pruning.
"""

from __future__ import annotations

import contextlib
import hashlib
import hmac
import importlib.metadata
import importlib.util
import json
import locale
import os
import signal
import stat
import sys
import sysconfig
import time
import warnings
import zlib
from collections.abc import Iterable, Mapping, Sequence
from contextvars import ContextVar
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Self

ENV_ENABLE = "ATLAS_GRAPH_CACHE"
ENV_DIR = "ATLAS_GRAPH_CACHE_DIR"
CACHE_SCHEMA = "atlas-autoform-cache/v8"
ENTRY_DOMAIN = b"atlas-autoform-cache-entry/v8\0"
DB_FILENAME = "cache.sqlite3"

PIN_FILES = ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")

# Third-party and startup top-level packages AutoformBot can load eagerly or lazily.
_WATCHED_TOP_MODULES = (
    "markdown",
    "pymdownx",
    "html5lib",
    "webencodings",
    "tomli",
    "psutil",
    "literature_links",
    "yaml",
    "markupsafe",
    "six",
    "mkdocs",
    "material",
    "sitecustomize",
    "usercustomize",
)

# Exclude only the cache control switches themselves and pytest's per-test label;
# every other environment variable (including TERM, COLUMNS, LINES, PWD, LANG,
# PYTHONPATH, GITHUB_*, etc.) is hashed verbatim.
_ENV_IGNORE = frozenset({ENV_ENABLE, ENV_DIR, "PYTEST_CURRENT_TEST"})

_BUSY_TIMEOUT_MS = 30_000
_WRITE_RETRIES = 4
_COMPRESS_THRESHOLD = 256
_MAX_ENV_KEYS_PER_NS = 2
_MAX_ROWS_PER_NS = 350_000
_GET_MANY_CHUNK = 400

_ACTIVE_SCOPE: ContextVar[tuple[Path | None, CheckCache | None] | None] = ContextVar(
    "_ACTIVE_SCOPE", default=None
)


@dataclass
class CacheStats:
    hits: int = 0
    misses: int = 0
    corrupt: int = 0
    writes: int = 0


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def stack_depth() -> int:
    """Return current Python call-stack depth at the caller's frame."""
    depth = 0
    frame = sys._getframe(1)
    while frame is not None:
        depth += 1
        frame = frame.f_back
    return depth


def int_max_str_digits() -> str:
    """Return the effective integer-string conversion digit limit as a canonical token."""
    getter = getattr(sys, "get_int_max_str_digits", None)
    if getter is None:
        return "UNSUPPORTED"
    return str(getter())


def _frame(digest: hashlib._Hash, *parts: bytes) -> None:
    for part in parts:
        digest.update(len(part).to_bytes(8, "big"))
        digest.update(part)


def _walk_regular_files(
    root: Path,
    base_rel: str,
    *,
    skip_dirs: frozenset[str] = frozenset({"__pycache__", ".pytest_cache", ".ruff_cache", ".venv", "node_modules"}),
) -> list[tuple[str, Path]] | None:
    """Return sorted ``(rel_posix, path)`` for all regular files under *root*,
    or ``None`` if any visited entry is a symlink or unreadable."""
    try:
        st = os.lstat(root)
    except FileNotFoundError:
        return []
    except OSError:
        return None
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
        return None
    found: list[tuple[str, Path]] = []
    stack: list[tuple[Path, str]] = [(root, base_rel)]
    while stack:
        current, rel = stack.pop()
        try:
            with os.scandir(current) as it:
                entries = sorted(it, key=lambda e: e.name)
        except OSError:
            return None
        for entry in entries:
            name = entry.name
            if name in skip_dirs or name.endswith((".pyc", ".pyo")):
                continue
            child_rel = f"{rel}/{name}" if rel else name
            try:
                est = entry.stat(follow_symlinks=False)
            except OSError:
                return None
            if stat.S_ISLNK(est.st_mode):
                return None
            if stat.S_ISDIR(est.st_mode):
                stack.append((Path(entry.path), child_rel))
            elif stat.S_ISREG(est.st_mode):
                found.append((child_rel, Path(entry.path)))
            else:
                return None
    found.sort(key=lambda item: item[0])
    return found


def _hash_single_file(digest: hashlib._Hash, label: str, path: Path) -> bool:
    """Hash one file (or record explicit absence). Returns False on symlink/error."""
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        _frame(digest, label.encode("utf-8"), b"ABSENT")
        return True
    except OSError:
        return False
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        return False
    try:
        data = path.read_bytes()
    except OSError:
        return False
    mode_bits = str(stat.S_IMODE(st.st_mode) & 0o111).encode("ascii")
    _frame(digest, label.encode("utf-8"), b"FILE", mode_bits, data)
    return True


def _hash_ext_tree_follow_symlinks(digest: hashlib._Hash, root: Path, label: str) -> bool:
    """Hash EVERY regular file (code, bytecode, and package data) under *root*,
    following symlinks with per-path ancestor cycle detection."""
    ext_skip = frozenset({".git", ".lake", ".venv"})
    try:
        rst = os.stat(root)
    except OSError:
        return False
    if not stat.S_ISDIR(rst.st_mode):
        return False
    root_id = (rst.st_dev, rst.st_ino)
    stack: list[tuple[Path, str, frozenset[tuple[int, int]]]] = [(root, "", frozenset({root_id}))]
    records: list[tuple[str, Path, os.stat_result]] = []
    while stack:
        cur, rel, ancestors = stack.pop()
        try:
            with os.scandir(cur) as it:
                entries = sorted(it, key=lambda e: e.name)
        except OSError:
            return False
        for entry in entries:
            name = entry.name
            if name in ext_skip:
                continue
            child_rel = f"{rel}/{name}" if rel else name
            try:
                est = os.stat(entry.path)
            except OSError:
                return False
            if stat.S_ISDIR(est.st_mode):
                ident = (est.st_dev, est.st_ino)
                if ident in ancestors:
                    return False
                stack.append((Path(entry.path), child_rel, ancestors | {ident}))
            elif stat.S_ISREG(est.st_mode):
                records.append((child_rel, Path(entry.path), est))
    records.sort(key=lambda item: item[0])
    label_b = label.encode("utf-8", "surrogateescape")
    for child_rel, fp, est in records:
        try:
            data = fp.read_bytes()
        except OSError:
            return False
        _frame(digest, b"EXT_FILE", label_b, child_rel.encode("utf-8", "surrogateescape"), data)
        # CPython's timestamp-based .pyc validation reads source (mtime & 0xffffffff, size & 0xffffffff):
        # hash source metadata whenever a corresponding .pyc exists so a touch-only change invalidates.
        if child_rel.endswith(".py"):
            has_pyc = fp.with_suffix(".pyc").is_file()
            if not has_pyc:
                with contextlib.suppress(NotImplementedError, OSError):
                    has_pyc = Path(importlib.util.cache_from_source(str(fp))).is_file()
            if has_pyc:
                meta = f"{int(est.st_mtime) & 0xFFFFFFFF}:{est.st_size & 0xFFFFFFFF}".encode("ascii")
                _frame(digest, b"PY_META", label_b, child_rel.encode("utf-8", "surrogateescape"), meta)
    return True


def _path_in_roots(path: Path, roots: frozenset[Path]) -> bool:
    for r in roots:
        if path == r or path.is_relative_to(r):
            return True
    return False


def _is_ignored_synthetic_top(top: str) -> bool:
    return (
        top in ("autoform_cli", "__main__", "__mp_main__", "cython_runtime", "tests")
        or top.startswith("_cython_")
    )


def _verify_module_in_roots(mod_name: str, mod: Any, roots: frozenset[Path]) -> bool:
    """Return True iff *mod* is builtin/frozen/synthetic-shim or resolves inside *roots*."""
    if mod is None or not mod_name:
        return True
    top = mod_name.split(".", 1)[0]
    if top in sys.builtin_module_names or _is_ignored_synthetic_top(top):
        return True
    spec = getattr(mod, "__spec__", None)
    origin = getattr(spec, "origin", None) if spec is not None else getattr(mod, "__file__", None)
    locs = getattr(spec, "submodule_search_locations", None) if spec is not None else None
    if origin in ("built-in", "frozen"):
        return True
    # Submodule dynamically attached under an already-verified top package (e.g. six.moves).
    if not origin and not locs:
        return mod_name != top
    if locs:
        for loc in locs:
            try:
                lrp = Path(loc).resolve()
            except OSError:
                return False
            if not _path_in_roots(lrp, roots):
                return False
    if origin:
        try:
            orp = Path(origin).resolve()
        except OSError:
            return False
        if not _path_in_roots(orp, roots):
            return False
    return True


def _verify_watched_origins_in_roots(digest: hashlib._Hash, roots: frozenset[Path]) -> bool:
    """Verify every loaded module and every watched lazy dependency resolves inside *roots*.

    Any shadowed local package (in CWD/repo_root), unresolvable spec exception, or
    unhashable loader returns False, disabling caching cleanly.
    """
    for mod_name, mod in list(sys.modules.items()):
        if not _verify_module_in_roots(mod_name, mod, roots):
            return False

    for top in sorted(_WATCHED_TOP_MODULES):
        try:
            spec = importlib.util.find_spec(top)
        except Exception:
            return False
        if spec is None:
            _frame(digest, b"MOD_SPEC", top.encode("utf-8"), b"ABSENT")
            continue
        origin = spec.origin
        locs = list(spec.submodule_search_locations) if spec.submodule_search_locations is not None else []
        if origin in ("built-in", "frozen"):
            _frame(digest, b"MOD_SPEC", top.encode("utf-8"), str(origin).encode("ascii"))
            continue
        if not origin and not locs:
            return False
        for loc in sorted(locs):
            try:
                lrp = Path(loc).resolve()
            except OSError:
                return False
            if not _path_in_roots(lrp, roots):
                return False
            _frame(digest, b"MOD_LOC", top.encode("utf-8"), str(lrp).encode("utf-8", "surrogateescape"))
        if origin:
            try:
                orp = Path(origin).resolve()
            except OSError:
                return False
            if not _path_in_roots(orp, roots):
                return False
            _frame(digest, b"MOD_ORIG", top.encode("utf-8"), str(orp).encode("utf-8", "surrogateescape"))
    return True


def _compute_env_and_roots(
    repo_root: Path | None, *, env: Mapping[str, str] | None = None
) -> tuple[str, frozenset[Path]] | None:
    """Compute ``(env_key, hashed_roots)`` or ``None`` if the environment cannot be safely covered."""
    eff_env = os.environ if env is None else env
    digest = hashlib.sha256(CACHE_SCHEMA.encode("ascii") + b"\0")
    root_res = repo_root.resolve() if repo_root is not None else None
    af_res = (root_res / "autoform").resolve() if root_res is not None else None
    pkg_dir = Path(__file__).resolve().parent
    pkg_parent = pkg_dir.parent
    cwd_res = Path.cwd().resolve()

    # 1. Python binary bytes, interpreter metadata, runtime limits, flags, warnings, encodings, locale.
    try:
        exe_real = Path(sys.executable).resolve()
        exe_hash = hashlib.sha256(exe_real.read_bytes()).digest()
    except OSError:
        return None
    _frame(
        digest,
        b"INTERP",
        os.path.abspath(sys.executable).encode("utf-8", "surrogateescape"),
        exe_hash,
        f"{sys.version_info[0]}.{sys.version_info[1]}.{sys.version_info[2]}".encode("ascii"),
        sys.platform.encode("ascii"),
        str(sys.maxsize).encode("ascii"),
        sys.implementation.name.encode("ascii"),
        sys.prefix.encode("utf-8", "surrogateescape"),
        sys.base_prefix.encode("utf-8", "surrogateescape"),
    )
    _frame(
        digest,
        b"LIMITS",
        int_max_str_digits().encode("ascii"),
        str(sys.getrecursionlimit()).encode("ascii"),
        repr(tuple(sys.flags)).encode("utf-8"),
        repr(tuple(sys.warnoptions)).encode("utf-8"),
        repr(warnings.filters).encode("utf-8", "surrogateescape"),
        sys.getdefaultencoding().encode("ascii"),
        sys.getfilesystemencoding().encode("ascii"),
        repr(locale.getlocale()).encode("utf-8", "surrogateescape"),
    )

    # 2. All installed package distributions.
    try:
        dists = sorted(
            (
                str(d.metadata.get("Name", "") if d.metadata else ""),
                str(d.version or ""),
                str(d.locate_file("")),
            )
            for d in importlib.metadata.distributions()
        )
    except OSError:
        return None
    for name, ver, loc in dists:
        _frame(digest, b"DIST", name.encode("utf-8", "replace"), ver.encode("utf-8", "replace"), loc.encode("utf-8", "replace"))

    # 3. Single fail-closed sys.path / PYTHONPATH rule: EVERY entry MUST be a covered root
    # (stdlib, explicit ABSENT, or completely hashed directory/archive). Empty "" (CWD),
    # repo_root, or an unhashed CWD immediately disables caching for the entire run.
    stdlib_dirs: set[Path] = set()
    for k in ("stdlib", "platstdlib"):
        raw_s = sysconfig.get_path(k) or ""
        if raw_s:
            with contextlib.suppress(OSError):
                stdlib_dirs.add(Path(raw_s).resolve())
    site_keep: set[Path] = set()
    for k in ("purelib", "platlib"):
        raw_s = sysconfig.get_path(k) or ""
        if raw_s:
            with contextlib.suppress(OSError):
                site_keep.add(Path(raw_s).resolve())

    hashed_roots: set[Path] = {pkg_dir.resolve(), *stdlib_dirs}

    raw_entries: list[str] = list(sys.path)
    pypath = eff_env.get("PYTHONPATH", "")
    if pypath:
        raw_entries = pypath.split(os.pathsep) + raw_entries

    seen_hashed: set[str] = set()
    for entry in raw_entries:
        if not entry:
            # Unhashed CWD entry ("") on sys.path: disable cache for the entire run.
            return None
        p = Path(entry)
        try:
            rp = p.resolve()
        except OSError:
            return None
        if root_res is not None and rp == root_res:
            # Unhashed repo root on sys.path: disable cache for the entire run.
            return None
        if rp == cwd_res and rp != pkg_parent and (af_res is None or rp != af_res):
            # Unhashed CWD on sys.path: disable cache for the entire run.
            return None
        sp = str(rp)
        if rp in stdlib_dirs and rp not in site_keep:
            _frame(digest, b"SYSPATH_STDLIB", sp.encode("utf-8", "surrogateescape"))
            continue
        _frame(digest, b"SYSPATH_ROOT", sp.encode("utf-8", "surrogateescape"))
        if sp in seen_hashed:
            continue
        seen_hashed.add(sp)
        try:
            est = os.stat(rp)
        except FileNotFoundError:
            _frame(digest, b"SYSPATH_ABSENT", sp.encode("utf-8", "surrogateescape"))
            continue
        except OSError:
            return None
        if stat.S_ISREG(est.st_mode):
            try:
                _frame(digest, b"SYSPATH_ZIP", sp.encode("utf-8", "surrogateescape"), rp.read_bytes())
            except OSError:
                return None
            hashed_roots.add(rp)
        elif stat.S_ISDIR(est.st_mode):
            if not _hash_ext_tree_follow_symlinks(digest, rp, sp):
                return None
            hashed_roots.add(rp)
        else:
            return None

    # 4. Complete effective process environment (every var except cache control switches).
    for key in sorted(eff_env):
        if key in _ENV_IGNORE:
            continue
        val = eff_env[key]
        _frame(digest, b"ENV", key.encode("utf-8", "surrogateescape"), val.encode("utf-8", "surrogateescape"))

    # 5. POSIX signal dispositions.
    for sig_name in ("SIGHUP", "SIGINT", "SIGTERM", "SIGPIPE"):
        sig = getattr(signal, sig_name, None)
        if sig is not None:
            handler = signal.getsignal(sig)
            tag = "IGN" if handler == signal.SIG_IGN else ("DFL" if handler == signal.SIG_DFL else "CUSTOM")
            _frame(digest, b"SIG", sig_name.encode("ascii"), tag.encode("ascii"))

    # 6. Running autoform_cli package + repo pins/metadata.
    pkg_files = _walk_regular_files(pkg_dir, "runtime:autoform_cli")
    if pkg_files is None:
        return None
    for rel, path in pkg_files:
        if not _hash_single_file(digest, rel, path):
            return None

    if repo_root is not None:
        root = repo_root.resolve()
        for pin in PIN_FILES:
            if not _hash_single_file(digest, f"pin:{pin}", root / pin):
                return None
        for extra in ("autoform/pyproject.toml", "autoform/uv.lock"):
            if not _hash_single_file(digest, f"cfg:{extra}", root / extra):
                return None
        repo_af = root / "autoform" / "autoform_cli"
        if (repo_af.exists() or os.path.islink(repo_af)) and repo_af.resolve() != pkg_dir:
            af_files = _walk_regular_files(repo_af, "repo:autoform_cli")
            if af_files is None:
                return None
            for rel, path in af_files:
                if not _hash_single_file(digest, rel, path):
                    return None
            hashed_roots.add(repo_af.resolve())

    # 7. Verify ALL currently loaded modules and watched third-party deps resolve strictly inside hashed_roots.
    frozen_roots = frozenset(hashed_roots)
    if not _verify_watched_origins_in_roots(digest, frozen_roots):
        return None

    return digest.hexdigest(), frozen_roots


def compute_env_key(repo_root: Path | None, *, env: Mapping[str, str] | None = None) -> str | None:
    """Compute a complete environment + toolchain + autoform_cli code fingerprint, or ``None`` if unsafe."""
    res = _compute_env_and_roots(repo_root, env=env)
    return None if res is None else res[0]


def _validate_cache_dir(cache_dir: Path) -> bool:
    """Create (if needed) and verify *cache_dir* has no symlinks and safe permissions."""
    if not cache_dir.is_absolute():
        return False
    probe = Path(cache_dir.anchor)
    for part in cache_dir.parts[1:]:
        probe = probe / part
        try:
            pst = os.lstat(probe)
        except FileNotFoundError:
            break
        except OSError:
            return False
        if stat.S_ISLNK(pst.st_mode):
            return False
    try:
        if not os.path.lexists(cache_dir):
            cache_dir.mkdir(parents=True, mode=0o700, exist_ok=True)
        st = os.lstat(cache_dir)
    except OSError:
        return False
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
        return False
    if os.name == "posix":
        if st.st_uid != os.geteuid():
            return False
        if (stat.S_IMODE(st.st_mode) & 0o022) != 0:
            return False
    for suffix in ("", "-wal", "-shm"):
        candidate = cache_dir / f"{DB_FILENAME}{suffix}"
        try:
            cst = os.lstat(candidate)
        except FileNotFoundError:
            continue
        except OSError:
            return False
        if stat.S_ISLNK(cst.st_mode) or not stat.S_ISREG(cst.st_mode):
            return False
    return True


def _entry_digest(namespace: str, env_key: str, item_key: str, payload: bytes) -> str | None:
    try:
        ns_b = namespace.encode("utf-8")
        ek_b = env_key.encode("ascii")
        ik_b = item_key.encode("utf-8")
    except UnicodeEncodeError:
        return None
    h = hashlib.sha256(ENTRY_DOMAIN)
    _frame(h, ns_b, ek_b, ik_b, payload)
    return h.hexdigest()


def _digests_match(stored: object, expected: str | None) -> bool:
    """Compare stored and expected hex digests as ASCII bytes (non-ASCII -> False, never TypeError)."""
    if expected is None or not isinstance(stored, str):
        return False
    try:
        return hmac.compare_digest(stored.encode("ascii"), expected.encode("ascii"))
    except UnicodeEncodeError:
        return False


def _encode_value(value: Any) -> bytes:
    raw = json.dumps(value, separators=(",", ":"), ensure_ascii=False, sort_keys=True).encode("utf-8")
    if len(raw) >= _COMPRESS_THRESHOLD:
        compressed = zlib.compress(raw, level=1)
        if len(compressed) + 1 < len(raw):
            return b"\x01" + compressed
    return b"\x00" + raw


def _decode_value(payload: bytes) -> tuple[bool, Any]:
    if not payload:
        return False, None
    flag = payload[0]
    body = payload[1:]
    try:
        if flag == 0:
            raw = body
        elif flag == 1:
            raw = zlib.decompress(body)
        else:
            return False, None
        return True, json.loads(raw.decode("utf-8"))
    except (zlib.error, UnicodeDecodeError, ValueError, RecursionError):
        return False, None


class CheckCache:
    """Verified SQLite-backed content-addressed cache with lazy sqlite3 import and true LRU row caps."""

    def __init__(
        self,
        cache_dir: Path,
        env_key: str,
        *,
        hashed_roots: frozenset[Path] = frozenset(),
        max_env_keys: int = _MAX_ENV_KEYS_PER_NS,
        max_rows_per_ns: int = _MAX_ROWS_PER_NS,
    ) -> None:
        self.cache_dir = cache_dir
        self.db_path = cache_dir / DB_FILENAME
        self.env_key = env_key
        self.hashed_roots = hashed_roots
        self.max_env_keys = max(1, max_env_keys)
        self.max_rows_per_ns = max(1, max_rows_per_ns)
        self.stats = CacheStats()
        self._sqlite3: Any = None
        self._conn: Any = None
        self._pid: int = os.getpid()
        self._initial_sys_path: tuple[str, ...] = tuple(sys.path)
        self._broken = False
        self._open()

    def _open(self) -> None:
        try:
            import sqlite3
        except ImportError:
            self._broken = True
            self._conn = None
            return
        self._sqlite3 = sqlite3
        try:
            conn = sqlite3.connect(
                str(self.db_path),
                timeout=_BUSY_TIMEOUT_MS / 1000.0,
                isolation_level=None,
            )
            conn.execute(f"PRAGMA busy_timeout = {_BUSY_TIMEOUT_MS}")
            conn.execute("PRAGMA auto_vacuum = INCREMENTAL")
            conn.execute("PRAGMA journal_mode = WAL")
            conn.execute("PRAGMA synchronous = NORMAL")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS entries (
                    namespace TEXT NOT NULL,
                    env_key   TEXT NOT NULL,
                    item_key  TEXT NOT NULL,
                    payload   BLOB NOT NULL,
                    digest    TEXT NOT NULL,
                    last_used REAL NOT NULL DEFAULT 0,
                    PRIMARY KEY (namespace, env_key, item_key)
                ) WITHOUT ROWID
                """
            )
            cols = {row[1] for row in conn.execute("PRAGMA table_info(entries)").fetchall()}
            if not {"namespace", "env_key", "item_key", "payload", "digest", "last_used"} <= cols:
                conn.close()
                self._broken = True
                self._conn = None
                return
            conn.execute("CREATE INDEX IF NOT EXISTS idx_entries_lru ON entries (namespace, env_key, last_used)")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS key_usage (
                    namespace TEXT NOT NULL,
                    env_key   TEXT NOT NULL,
                    last_used REAL NOT NULL,
                    PRIMARY KEY (namespace, env_key)
                ) WITHOUT ROWID
                """
            )
            if os.name == "posix":
                with contextlib.suppress(OSError):
                    os.chmod(self.db_path, 0o600)
            self._conn = conn
        except (sqlite3.Error, OSError):
            self._broken = True
            self._conn = None

    def _ensure_conn(self) -> Any:
        if self._broken:
            return None
        if tuple(sys.path) != self._initial_sys_path:
            self._broken = True
            return None
        if os.getpid() != self._pid:
            self._conn = None
            self._pid = os.getpid()
            self._open()
        return self._conn

    def modules_covered(self, before_modules: set[str]) -> bool:
        """Verify every module newly loaded since *before_modules* resides inside ``self.hashed_roots``.

        If any newly loaded module came from an unhashed location (e.g., lazy ``scripts.policy``
        inside a repo root) or an unhashable loader, marks this cache broken and returns False.
        """
        if not self.hashed_roots:
            return True
        for mod_name in set(sys.modules) - before_modules:
            if not _verify_module_in_roots(mod_name, sys.modules.get(mod_name), self.hashed_roots):
                self._broken = True
                return False
        return True

    def close(self) -> None:
        if self._conn is not None:
            if os.getpid() == self._pid:
                with contextlib.suppress(Exception):
                    self._conn.close()
            self._conn = None

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def get_many(self, namespace: str, item_keys: Sequence[str]) -> dict[str, Any]:
        """Fetch and verify ONLY the requested *item_keys* in *namespace*, refreshing LRU timestamps on hit."""
        conn = self._ensure_conn()
        if conn is None or not item_keys:
            return {}
        sqlite3 = self._sqlite3
        valid_keys: list[str] = []
        seen: set[str] = set()
        for k in item_keys:
            if k in seen:
                continue
            try:
                k.encode("utf-8")
            except UnicodeEncodeError:
                continue
            seen.add(k)
            valid_keys.append(k)
        if not valid_keys:
            return {}
        loaded: dict[str, Any] = {}
        try:
            for start in range(0, len(valid_keys), _GET_MANY_CHUNK):
                chunk = valid_keys[start : start + _GET_MANY_CHUNK]
                placeholders = ",".join("?" for _ in chunk)
                cursor = conn.execute(
                    f"SELECT item_key, payload, digest FROM entries "
                    f"WHERE namespace = ? AND env_key = ? AND item_key IN ({placeholders})",
                    (namespace, self.env_key, *chunk),
                )
                for item_key, payload, digest in cursor:
                    if not isinstance(item_key, str) or not isinstance(payload, (bytes, bytearray)):
                        self.stats.corrupt += 1
                        continue
                    payload_bytes = bytes(payload)
                    expected = _entry_digest(namespace, self.env_key, item_key, payload_bytes)
                    if not _digests_match(digest, expected):
                        self.stats.corrupt += 1
                        continue
                    ok, value = _decode_value(payload_bytes)
                    if not ok:
                        self.stats.corrupt += 1
                        continue
                    loaded[item_key] = value
        except sqlite3.Error:
            self._broken = True
            self.stats.corrupt += 1
            return {}

        if loaded:
            now = time.time()
            hit_keys = list(loaded.keys())
            with contextlib.suppress(sqlite3.Error):
                conn.execute("BEGIN IMMEDIATE")
                for start in range(0, len(hit_keys), _GET_MANY_CHUNK):
                    chunk = hit_keys[start : start + _GET_MANY_CHUNK]
                    placeholders = ",".join("?" for _ in chunk)
                    conn.execute(
                        f"UPDATE entries SET last_used = ? "
                        f"WHERE namespace = ? AND env_key = ? AND item_key IN ({placeholders})",
                        (now, namespace, self.env_key, *chunk),
                    )
                conn.execute(
                    "INSERT OR REPLACE INTO key_usage (namespace, env_key, last_used) VALUES (?, ?, ?)",
                    (namespace, self.env_key, now),
                )
                conn.execute("COMMIT")
            if conn.in_transaction:
                with contextlib.suppress(sqlite3.Error):
                    conn.execute("ROLLBACK")
        return loaded

    def _prune(self, conn: Any, namespace: str) -> None:
        rows = conn.execute(
            "SELECT env_key FROM key_usage WHERE namespace = ? ORDER BY last_used DESC",
            (namespace,),
        ).fetchall()
        for (ek,) in rows[self.max_env_keys :]:
            conn.execute("DELETE FROM entries WHERE namespace = ? AND env_key = ?", (namespace, ek))
            conn.execute("DELETE FROM key_usage WHERE namespace = ? AND env_key = ?", (namespace, ek))

        cnt_row = conn.execute(
            "SELECT COUNT(*) FROM entries WHERE namespace = ? AND env_key = ?",
            (namespace, self.env_key),
        ).fetchone()
        count = int(cnt_row[0]) if cnt_row else 0
        excess = count - self.max_rows_per_ns
        if excess > 0:
            conn.execute(
                """
                DELETE FROM entries
                WHERE namespace = ? AND env_key = ? AND item_key IN (
                    SELECT item_key FROM entries
                    WHERE namespace = ? AND env_key = ?
                    ORDER BY last_used ASC
                    LIMIT ?
                )
                """,
                (namespace, self.env_key, namespace, self.env_key, excess),
            )

    def put_many(self, namespace: str, items: Iterable[tuple[str, Any]]) -> None:
        conn = self._ensure_conn()
        if conn is None:
            return
        sqlite3 = self._sqlite3
        now = time.time()
        prepared: list[tuple[str, str, str, bytes, str, float]] = []
        for item_key, value in items:
            try:
                payload = _encode_value(value)
            except (TypeError, ValueError, UnicodeEncodeError):
                continue
            digest = _entry_digest(namespace, self.env_key, item_key, payload)
            if digest is None:
                continue
            prepared.append((namespace, self.env_key, item_key, payload, digest, now))
        if not prepared:
            return
        for attempt in range(_WRITE_RETRIES):
            try:
                conn.execute("BEGIN IMMEDIATE")
                conn.executemany(
                    "INSERT OR REPLACE INTO entries (namespace, env_key, item_key, payload, digest, last_used) "
                    "VALUES (?, ?, ?, ?, ?, ?)",
                    prepared,
                )
                conn.execute(
                    "INSERT OR REPLACE INTO key_usage (namespace, env_key, last_used) VALUES (?, ?, ?)",
                    (namespace, self.env_key, now),
                )
                self._prune(conn, namespace)
                conn.execute("COMMIT")
                with contextlib.suppress(sqlite3.Error):
                    conn.execute("PRAGMA incremental_vacuum(200)")
                self.stats.writes += len(prepared)
                return
            except sqlite3.OperationalError as exc:
                with contextlib.suppress(sqlite3.Error):
                    conn.execute("ROLLBACK")
                if ("locked" in str(exc).lower() or "busy" in str(exc).lower()) and attempt + 1 < _WRITE_RETRIES:
                    time.sleep(0.05 * (attempt + 1))
                    continue
                return
            except sqlite3.Error:
                with contextlib.suppress(sqlite3.Error):
                    conn.execute("ROLLBACK")
                self._broken = True
                return

    def put(self, namespace: str, item_key: str, value: Any) -> None:
        self.put_many(namespace, ((item_key, value),))


def active(
    repo_root: Path | None = None,
    *,
    env: Mapping[str, str] | None = None,
    max_rows_per_ns: int = _MAX_ROWS_PER_NS,
) -> CheckCache | None:
    """Return an open :class:`CheckCache` when caching is explicitly enabled, else ``None``."""
    eff_env = os.environ if env is None else env
    if eff_env.get(ENV_ENABLE) != "1":
        return None
    raw_dir = eff_env.get(ENV_DIR, "").strip()
    if not raw_dir:
        return None
    cache_dir = Path(raw_dir)
    if not _validate_cache_dir(cache_dir):
        return None
    res = _compute_env_and_roots(repo_root, env=eff_env)
    if res is None:
        return None
    env_key, hashed_roots = res
    cache = CheckCache(cache_dir, env_key, hashed_roots=hashed_roots, max_rows_per_ns=max_rows_per_ns)
    if cache._broken:
        cache.close()
        return None
    return cache


def enter_scope(repo_root: Path | None = None) -> tuple[CheckCache | None, object | None, bool]:
    """Open (or reuse an enclosing) cache scope without adding caller stack frames."""
    if os.environ.get(ENV_ENABLE) != "1":
        return None, None, False
    scoped = _ACTIVE_SCOPE.get()
    resolved = repo_root.resolve() if repo_root is not None else None
    if scoped is not None:
        outer_root, outer_cache = scoped
        if outer_root == resolved:
            return outer_cache, None, False
        if (
            outer_root is not None
            and resolved is not None
            and not (resolved / "lean-toolchain").exists()
            and not (resolved / "lake-manifest.json").exists()
        ):
            return outer_cache, None, False
    cache = active(repo_root)
    token = _ACTIVE_SCOPE.set((resolved, cache))
    return cache, token, True


def exit_scope(state: tuple[CheckCache | None, object | None, bool]) -> None:
    cache, token, owned = state
    if owned:
        if token is not None:
            _ACTIVE_SCOPE.reset(token)  # type: ignore[arg-type]
        if cache is not None:
            cache.close()


def enter_check_scope(
    lean_root: Path | None, blueprint_dir: str | Path
) -> tuple[CheckCache | None, object | None, bool] | None:
    if os.environ.get(ENV_ENABLE) != "1":
        return None
    try:
        cache_root = (
            Path(lean_root).expanduser().resolve()
            if lean_root is not None
            else Path(blueprint_dir).expanduser().resolve().parent
        )
    except OSError:
        return None
    return enter_scope(cache_root)
