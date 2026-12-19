"""A new project, for the tests that render a blueprint: the blueprint's fixed pages, naming the project."""

from __future__ import annotations

from pathlib import Path

_PAGES = {
    "README.md": "# {title}\n\n- [Roadmap](roadmap/README.md)\n- [Coverage](coverage/README.md)\n",
    "roadmap/README.md": "# {title} roadmap\n\nNo chapters yet.\n",
    "coverage/README.md": "# Coverage contract\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
    "| Project scope | `MAPPED` | The source areas this roadmap must disposition |\n",
    "sources/README.md": "# Sources\n\nNo sources recorded yet.\n",
}


def new_project(root: Path, *, title: str) -> None:
    """Write a project with no article yet into *root*: blueprint/ with its landing page, roadmap, coverage contract
    and sources, for a project named *title*."""
    for page, text in _PAGES.items():
        (root / "blueprint" / page).parent.mkdir(parents=True, exist_ok=True)
        (root / "blueprint" / page).write_text(text.format(title=title), encoding="utf-8")
