"""The Cited by list render ends a source note's page with (#593).

Each published article whose ``## Sources`` links a note is listed on the note's page, under the heading of the
note its link names, or under the note as a whole, with the link's own labels beside it, which give the locator.
The section is written after the site's checks of each page, so a title, a label and a heading go into it only as
the text, code and formulas the site reads in them, each written so the site reads it back as that one part.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

from ..graph import Graph, _containers
from .integrated_page import _converted_reading, _Element
from .site_index import _reading_label, _shown_title

#: What Markdown, raw HTML, attribute lists or the math extension could read as markup in plain text.
_MARKUP = frozenset("\\`*_{}[]<>&$|~^")

#: Per note, by the fragment each citation names ("" for the note as a whole), each citing article's labels.
Citations = dict[str, dict[str, list[str]]]


def cited_notes(graph: Graph, published: Mapping[str, object]) -> dict[Path, Citations]:
    """The citations of each note, by its resolved path, from the articles in *published*.

    A chapter or part page, an article the roadmap's folders give children, is left out: its role is recorded, and
    it lists the notes of its part rather than citing a passage. One article's links to one place in a note, however
    they spell it, give one entry with each of their labels.
    """

    containers = _containers(graph)
    cited: dict[Path, Citations] = {}
    for node in graph.nodes.values():
        if node.id not in published or node.id in containers:
            continue
        for target, label in node.source_labels:
            try:
                parts = urlsplit(target)
                if parts.scheme or parts.netloc or not parts.path:
                    continue
                note = (node.path.parent / unquote(parts.path)).resolve()
            except (OSError, ValueError):
                # A malformed target, such as an unclosed IPv6 host or a NUL, names no note; the check that reads it
                # already warns, and render publishes it as written.
                continue
            labels = cited.setdefault(note, {}).setdefault(unquote(parts.fragment), {}).setdefault(node.id, [])
            if label and label not in labels:
                labels.append(label)
    return cited


def cited_by(page: str, citations: Citations, *, graph: Graph, links: Mapping[str, str], order: Sequence[str]) -> str:
    """The Cited by section for a note whose published Markdown is *page*.

    Citations are grouped by the heading their fragment names, in the page's order, after those of the note as a
    whole, which also take a fragment the page has no heading for. The headings are read as the site converts the
    page, so a note published as HTML has them too. Articles follow the book's reading order.
    """

    headings = {
        element.attrs["id"]: _written(element)
        for element in _converted_reading(page).descendants()
        if element.level() and element.attrs.get("id")
    }
    groups: dict[str, dict[str, list[str]]] = {"": {}}
    groups.update((anchor, {}) for anchor in headings)
    for fragment, articles in citations.items():
        group = groups[fragment if fragment in headings else ""]
        for node_id, labels in articles.items():
            group.setdefault(node_id, []).extend(label for label in labels if label not in group.get(node_id, ()))
    place = {node_id: index for index, node_id in enumerate(order)}
    count = len({node_id for group in groups.values() for node_id in group})
    out = ["## Cited by", "", f"{count} {'article cites' if count == 1 else 'articles cite'} this note.", ""]
    for anchor, group in groups.items():
        if not group:
            continue
        depth = ""
        if anchor:
            out.append(f"- [{headings[anchor]}](#{quote(anchor, safe='')})")
            depth = "    "
        for node_id in sorted(group, key=lambda node_id: (place.get(node_id, len(place)), node_id)):
            shown = "; ".join(_inline(label) for label in group[node_id])
            out.append(
                f"{depth}- [{_inline(graph.nodes[node_id].title)}]({_link(links[node_id])})"
                + (f": {shown}" if shown else "")
            )
    return "\n".join(out) + "\n"


def _link(href: str) -> str:
    """*href* with its fragment percent-encoded, so the site reads it as written, as the path already is."""

    path, hashed, fragment = href.partition("#")
    return f"{path}#{quote(fragment, safe='')}" if hashed else path


def _inline(text: str) -> str:
    """Authored inline text, a title or a link's label, as the parts the site reads in it: its formulas and code,
    which only the converter wrote, and the rest as text; one holding raw HTML, a link or an image is text as typed.
    """

    reading = _reading_label(text, require_math=False)
    if reading is None:
        return _literal(" ".join(_shown_title(text).split()))
    return "".join(_part(kind, value) for kind, value in reading["parts"])


def _written(element: _Element) -> str:
    """A heading the site converted, as the parts it shows: its formulas and code, and the rest as text."""

    out = []
    for child in element.children:
        if isinstance(child, str):
            out.append(_part("text", child))
        elif child.tag in {"span", "div"} and child.classes() == {"arithmatex"}:
            out.append(_part("math", child.text()))
        elif child.tag == "code":
            out.append(_part("code", child.text()))
        else:
            out.append(_written(child))
    return " ".join("".join(out).split())


def _part(kind: str, value: str) -> str:
    """One part written so the site reads it back as that part alone: a formula as one span holding its TeX, code
    as one code element, text as text, with every character the site could read as markup a character reference."""

    if kind == "math":
        return f'<span class="arithmatex">{_literal(value)}</span>'
    if kind == "code":
        return f"<code>{_literal(value)}</code>"
    return _literal(value)


def _literal(text: str) -> str:
    return "".join(f"&#{ord(character)};" if character in _MARKUP else character for character in text)
