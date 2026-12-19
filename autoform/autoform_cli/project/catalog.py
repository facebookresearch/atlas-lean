"""The canonical spelling of a Lean toolchain, as elan resolves it."""

from __future__ import annotations

import re

_ELAN_LEAN4_RELEASE = re.compile(
    r"(?:(?:leanprover/lean4:)?v?)([0-9]+\.[0-9]+\.[0-9]+(?:-[^ \t\r\n]+)?)"
)


def canonical_lean_toolchain(toolchain: str) -> str:
    """Expand the stable Lean release aliases that elan resolves identically."""

    match = _ELAN_LEAN4_RELEASE.fullmatch(toolchain)
    return f"leanprover/lean4:v{match.group(1)}" if match is not None else toolchain
