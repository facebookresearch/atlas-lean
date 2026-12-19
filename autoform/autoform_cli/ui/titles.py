"""A page's title as the graph's scripts read it: its first H1 outside code fences and comments."""

from __future__ import annotations

from ..markdown import HEADING as _HEADING
from ..markdown import mask_fences_and_comments


def _first_h1(text: str) -> str | None:
    for line in mask_fences_and_comments(text.splitlines()):
        heading = _HEADING.match(line)
        if heading is not None and len(heading.group(1)) == 1:
            return heading.group(2).strip()
    return None
