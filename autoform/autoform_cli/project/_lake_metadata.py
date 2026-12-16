"""Pure Lake metadata decoding used by the library commands.

This module mirrors only the Lake syntax and resolution fields that Autoform
reads, following Lake 4.32.2. It performs no filesystem, process, Git, or
network I/O; orchestration and diagnostics remain in
:mod:`autoform_cli.library.locate`.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from ..lean import _ID_LETTER, _ID_REST

_LAKE_VERSION = re.compile(r"([0-9]+)\.([0-9]+)\.([0-9]+)(?:-[^ \t\r\n]+)?")  # Lake's StdVer
_URL_CREDENTIALS = re.compile(r"^([A-Za-z][A-Za-z0-9+.-]*://)[^/@]*@")
_URL_QUERY_OR_FRAGMENT = re.compile(r"([?#]).*", re.S)
# One Lean name component, quoted, an identifier or a number, and the dot after it if any.
# Unlike lean.py's source scanner, and as in Lean, a quoted component may hold `«`.
_NAME_COMPONENT = re.compile(rf"(?:«([^»]*)»|([{_ID_LETTER}]{_ID_REST})|([0-9]+))(\.?)")


class JsonInteger(str):
    """A JSON integer kept as bounded input text instead of materialized as a Python bigint."""


@dataclass(frozen=True, slots=True)
class MathlibLock:
    """A Lake manifest or package-overrides entry for Mathlib."""

    type: str
    source: str
    inherited: bool
    url: str | None = None
    input_rev: str | None = None
    rev: str | None = None
    dir: str | None = None
    sub_dir: str | None = None
    config_file: str | None = None
    manifest_file: str | None = None

    @property
    def loads_like_a_release(self) -> bool:
        """Whether Lake loads Mathlib from its repository root with its own lakefile and manifest."""

        return (
            self.type == "git"
            and self.sub_dir in (None, "", ".", "./")
            # Extensionless `lakefile` is Lake's default and resolves by
            # preferring lakefile.lean before lakefile.toml.
            and self.config_file in ("lakefile", "lakefile.lean")
            and self.manifest_file == "lake-manifest.json"
        )


def validate_manifest_root(payload: dict[str, object]) -> None:
    """Validate every field decoded by ``Lake.Manifest.fromJson?`` in 4.32."""

    name = payload.get("name")
    if name is not None and (type(name) is not str or _canonical_manifest_name(name) is None):
        raise ValueError("name")
    json_default(payload, "lakeDir", ".lake", str)
    json_default(payload, "fixedToolchain", False, bool)
    json_default(payload, "packagesDir", None, str)


def decode_package_entry(entry: object, source: str) -> tuple[tuple[tuple[str, str], ...], MathlibLock]:
    """Mirror ``Lake.PackageEntry.fromJson?`` for the current manifest layout."""

    if type(entry) is not dict:
        raise ValueError("package entry")
    name = _canonical_manifest_name(_json_required(entry, "name", str))
    if name is None:
        raise ValueError("package name")
    json_default(entry, "scope", "", str)
    inherited = _json_required(entry, "inherited", bool)
    config_file = json_default(entry, "configFile", "lakefile", str)
    manifest_file = json_default(entry, "manifestFile", "lake-manifest.json", str)
    package_type = _json_required(entry, "type", str)
    common = {
        "source": source,
        "inherited": inherited,
        "config_file": config_file,
        "manifest_file": manifest_file,
    }
    if package_type == "path":
        return name, MathlibLock("path", dir=_json_required(entry, "dir", str), **common)
    if package_type != "git":
        raise ValueError("package type")
    return name, MathlibLock(
        "git",
        url=_redact(_json_required(entry, "url", str)),
        input_rev=json_default(entry, "inputRev", None, str),
        rev=_json_required(entry, "rev", str),
        sub_dir=json_default(entry, "subDir", None, str),
        **common,
    )


def _json_required(mapping: dict[str, object], key: str, expected: type):
    if key not in mapping or type(mapping[key]) is not expected:
        raise ValueError(key)
    return mapping[key]


def json_default(mapping: dict[str, object], key: str, default, expected: type):
    value = mapping.get(key)
    if value is None:
        return default
    if type(value) is not expected:
        raise ValueError(key)
    return value


def manifest_layout(version: object) -> str | None:
    """Lake reads versions from 0.5.0 through any 1.x; versions before 0.7 are legacy."""

    if isinstance(version, JsonInteger):
        numeric_version = _normalize_unsigned_decimal(version)
        if numeric_version is None or _decimal_less_than(numeric_version, "5"):
            return None
        return "legacy" if _decimal_less_than(numeric_version, "7") else "current"
    if type(version) is not str or (match := _LAKE_VERSION.fullmatch(version)) is None:
        return None
    major, minor, _patch = (_normalize_decimal(part) for part in match.groups())
    if major == "1":
        return "current"
    if major != "0" or _decimal_less_than(minor, "5"):
        return None
    return "legacy" if _decimal_less_than(minor, "7") else "current"


def _normalize_unsigned_decimal(value: str) -> str | None:
    if not value or any(character < "0" or character > "9" for character in value):
        return None
    return _normalize_decimal(value)


def _normalize_decimal(value: str) -> str:
    """Canonicalize known ASCII digits without constructing an unbounded integer."""

    return value.lstrip("0") or "0"


def _decimal_less_than(left: str, right: str) -> bool:
    return (len(left), left) < (len(right), right)


def _redact(url: str | None) -> str | None:
    """Hide a Git URL's embedded credentials, query, and fragment, since reports end up in logs.

    The ``***@``, ``?***`` or ``#***`` marker stays, so a redacted URL never matches a catalog URL. When a ``?``
    or ``#`` comes before the credentials' ``@``, everything after ``scheme://`` becomes ``***``, which still never
    matches a catalog URL.
    """

    if url is None:
        return None
    credentials = _URL_CREDENTIALS.match(url)
    marker = _URL_QUERY_OR_FRAGMENT.search(url)
    if credentials and marker and marker.start() < credentials.end():
        return credentials.group(1) + "***"
    return _URL_QUERY_OR_FRAGMENT.sub(r"\1***", _URL_CREDENTIALS.sub(r"\1***@", url))


def _is_name(value: object) -> bool:
    # Lake's stringToLegalOrSimpleName accepts even the empty string by
    # falling back to a simple escaped Name.
    return type(value) is str


def _canonical_manifest_name(value: str) -> tuple[tuple[str, str], ...] | None:
    """Return the structural Name produced by JSON's strict ``String.toName``."""

    if value == "[anonymous]":
        return ()
    return _split_lean_name(value)


def canonical_toml_name(value: str) -> tuple[tuple[str, str], ...]:
    """Return Lake's Name, including TOML's simple-name fallback."""

    parts = _split_lean_name(value)
    return (("str", value),) if parts is None else parts


def _split_lean_name(value: str) -> tuple[tuple[str, str], ...] | None:
    parts: list[tuple[str, str]] = []
    index = 0
    while component := _NAME_COMPONENT.match(value, index):
        quoted, identifier, number, dot = component.groups()
        parts.append(("str", identifier or quoted) if number is None else ("num", _normalize_decimal(number)))
        index = component.end()
        if not dot:
            return tuple(parts) if index == len(value) else None
    return None
