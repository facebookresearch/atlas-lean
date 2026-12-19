from __future__ import annotations

from pathlib import Path

import pytest

from autoform_cli.graph import GraphValidationError, load_graph
from tests.facts_fixture import write_annotated


def _article(path: Path, title: str, article_id: str | None = None) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    frontmatter = f"article_id: {article_id}\n" if article_id else ""
    path.write_text(f"---\n{frontmatter}---\n\n# {title}\n", encoding="utf-8")


def _blueprint(tmp_path: Path) -> Path:
    blueprint = tmp_path / "blueprint"
    _article(blueprint / "roadmap/README.md", "Roadmap")
    _article(blueprint / "roadmap/chapter/README.md", "Chapter")
    _article(blueprint / "roadmap/chapter/result.md", "Result")
    return blueprint


def test_graph_loads_valid_article_id_and_preserves_path_key(tmp_path: Path) -> None:
    blueprint = _blueprint(tmp_path)
    article_id = "af_0123456789abcdef01234567"
    write_annotated(blueprint / "roadmap/chapter/result.md", f"---\narticle_id: {article_id}\n---\n\n# Result\n")

    graph = load_graph(blueprint)

    assert graph.nodes["chapter/result"].id == "chapter/result"
    assert graph.nodes["chapter/result"].article_id == article_id


def test_graph_rejects_malformed_and_duplicate_article_ids(tmp_path: Path) -> None:
    blueprint = _blueprint(tmp_path)
    _article(blueprint / "roadmap/chapter/result.md", "Result", "result")
    with pytest.raises(GraphValidationError, match="malformed article_id"):
        load_graph(blueprint, frontmatter_facts=True)

    duplicate = "af_0123456789abcdef01234567"
    _article(blueprint / "roadmap/chapter/README.md", "Chapter", duplicate)
    _article(blueprint / "roadmap/chapter/result.md", "Result", duplicate)
    with pytest.raises(GraphValidationError, match="duplicate article_id"):
        load_graph(blueprint, frontmatter_facts=True)
