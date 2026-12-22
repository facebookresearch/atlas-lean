"""Strict JSON loading hook: no non-finite numbers."""

from __future__ import annotations


def reject_json_constant(value: str) -> None:
    raise ValueError(f"non-finite JSON number {value!r}")
