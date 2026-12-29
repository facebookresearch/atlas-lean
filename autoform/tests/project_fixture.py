"""A new project, for the tests that render a blueprint or build its site: the blueprint's fixed pages, and the MkDocs
configuration and theme of the example project (fixtures/cabannes-thesis-project), naming the project."""

from __future__ import annotations

import json
import re
import shutil
from pathlib import Path

_EXAMPLE = Path(__file__).resolve().parent / "fixtures" / "cabannes-thesis-project"
_PAGES = {
    "README.md": "# {title}\n\n- [Roadmap](roadmap/README.md)\n- [Coverage](coverage/README.md)\n",
    "roadmap/README.md": "# {title} roadmap\n\nNo chapters yet.\n",
    "coverage/README.md": "# Coverage contract\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
    "| Project scope | `MAPPED` | The source areas this roadmap must disposition |\n",
    "sources/README.md": "# Sources\n\nNo sources recorded yet.\n",
}


def new_project(root: Path, *, title: str, repository_url: str = "") -> None:
    """Write a project with no article yet into *root*: blueprint/ with its landing page, roadmap, coverage contract
    and sources, and mkdocs.yml and theme/ for a site named *title* whose repository is *repository_url*."""
    for page, text in _PAGES.items():
        (root / "blueprint" / page).parent.mkdir(parents=True, exist_ok=True)
        (root / "blueprint" / page).write_text(text.format(title=title), encoding="utf-8")
    named = {"site_name": title, "repo_url": repository_url}
    config = re.sub(r"(?m)^(site_name|repo_url): .*$",
                    lambda line: f"{line[1]}: {json.dumps(named[line[1]], ensure_ascii=False)}",
                    (_EXAMPLE / "mkdocs.yml").read_text(encoding="utf-8"))
    (root / "mkdocs.yml").write_text(config, encoding="utf-8")
    shutil.copytree(_EXAMPLE / "theme", root / "theme")
