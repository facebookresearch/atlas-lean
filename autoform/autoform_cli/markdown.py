"""Shared Markdown primitives for the deterministic blueprint checks.

The audit, the coverage contract, and the renderer must agree on what counts as
published Markdown, so they share the rules this module holds.

Two ideas run through everything here:

* Only *visible* Markdown carries meaning. Fenced code blocks, indented code
  blocks, and HTML comments are documentation about a contract, never the
  contract itself.
* Line numbers are part of the diagnostic. Masking never changes how many lines
  a document has, so a caller can always report the author's own line number.

Where a rule has to predict what a reader sees, it follows the configured
renderer rather than an approximation of it. Anchor generation in particular
reproduces Python-Markdown's ``toc`` slugging and unique-ID behaviour, because a
checker that guesses at anchors both rejects valid fragments and accepts
fragments that never appear on the published page. ``tests/test_markdown.py``
holds a differential test that compares this module against Python-Markdown
itself, so the two cannot drift apart unnoticed.

Fences and comments are read differently for an article alone and on a page.
A fence closes only on a bare fence line; for the graph and the audit, a later
bare line of the same character and at least the opener's length closes it,
and a fence that never closes is read as plain text, so it hides no heading or
dependency link. On a chapter page, where ``pymdownx.superfences`` asks for the
opener's exact length and indent, an unclosed fence can pair with a later
article's closing fence and hide everything between them, which is why
``check`` warns about one and the site shows that page as typed. The page can
also pair an unclosed backtick fence line with a later backtick run in the same
paragraph and show the text between as inline code; a link there is no link on
the page but is still read as a dependency. An HTML comment that never closes
hides every later heading and dependency link, and the part of the article it
opens in (statement or section) keeps the rest.
"""

from __future__ import annotations

import bisect
import html
import itertools
import json
import os
import re
from collections import Counter, deque
from collections.abc import Callable, Collection, Mapping
from dataclasses import dataclass, field
from functools import lru_cache
from itertools import groupby, pairwise
from pathlib import Path
from types import SimpleNamespace
from urllib.parse import quote, unquote, urlsplit
from xml.etree.ElementTree import Element

import html5lib
import markdown as pymarkdown
from markdown.blockprocessors import HRProcessor, ReferenceProcessor
from markdown.inlinepatterns import (
    AUTOLINK_RE,
    AUTOMAIL_RE,
    ENTITY_RE,
    ESCAPE_RE,
    LINK_RE,
    LinkInlineProcessor,
    ReferenceInlineProcessor,
)
from markdown.util import AMP_SUBSTITUTE, HTML_PLACEHOLDER_RE, AtomicString
from pymdownx.arithmatex import (
    RE_BRACKET_BLOCK,
    RE_BRACKET_INLINE,
    RE_DOLLAR_BLOCK,
    RE_SMART_DOLLAR_INLINE,
    RE_TEX_BLOCK,
)
from pymdownx.highlight import HighlightExtension
from pymdownx.superfences import fence_div_format

from ._fs import directory_path, is_within, resolve, resolved_path

#: The class pymdownx.arithmatex gives each formula it finds in the site's
#: Markdown. The page's MathJax reads these elements and no other text, so the
#: site's own navigation shows its TeX as typed, but for the titles render
#: writes (statement headings and Next up) and the titles and
#: summaries the dependency explorer draws, which are marked with this class.
FORMULA_CLASS = "arithmatex"

#: The Markdown extensions the generated `mkdocs.yml` enables, and their
#: settings. Anchor prediction builds a real converter from these, so the site's
#: configuration and the checker's idea of it cannot be two different things.
#: `tests/test_markdown.py` asserts this matches the shipped template.
SITE_EXTENSIONS: tuple[str, ...] = (
    "attr_list",
    "toc",
    "md_in_html",
    "tables",
    "pymdownx.arithmatex",
    "pymdownx.superfences",
)
SITE_EXTENSION_CONFIGS: dict[str, dict[str, object]] = {
    "toc": {"toc_depth": "2-3"},
    "pymdownx.arithmatex": {"generic": True},
    "pymdownx.superfences": {
        "custom_fences": [
            {"name": "mermaid", "class": "mermaid", "format": fence_div_format},
        ]
    },
}

#: The file names MkDocs converts to pages, as ``mkdocs.utils.markdown_extensions``
#: lists them. A file so named in the vault is a page on the site, whoever wrote it.
PAGE_SUFFIXES = (".markdown", ".mdown", ".mkdn", ".mkd", ".md")

#: A published heading's ID, read back out of the rendered HTML.
_HEADING_ID = re.compile(r"<h[1-6][^>]*\bid=\"([^\"]*)\"", re.IGNORECASE)

#: Link schemes that are resolved by the reader's browser, not by this checker.
EXTERNAL_SCHEMES = frozenset({"http", "https"})

HEADING = re.compile(r"^ {0,3}(#{1,6})[ \t]+(.+?)[ \t]*#*[ \t]*$")
FENCE = re.compile(r"^ {0,3}(`{3,}(?=[^`]*$)|~{3,})")
INLINE_CODE = re.compile(r"(`+).*?\1")

#: A closing fence carries nothing but its marker. ``pymdownx.superfences`` keeps
#: ````` trailing`` inside the code block, so treating it as a closer would expose
#: content that is still fenced when the page renders.
FENCE_CLOSE = re.compile(r"^ {0,3}(`{3,}|~{3,})[ \t]*$")

#: The destination of an inline link, just after its label. The closing
#: parenthesis is required: a target such as ``[Node](../roadmap/node.md``
#: renders as literal text, so accepting it would let unrendered evidence
#: satisfy a coverage disposition.
_INLINE_TARGET = re.compile(r"\(\s*(<[^>]+>|[^)\s]+)(?:\s+[^)]*)?\)")
#: The same destination in a block, where a title after it may run onto the
#: next line: as on the site, the title is quoted or holds only balanced
#: parentheses, so a parenthesis that never closes leaves the link unclosed.
#: The target is the first word, as in a line read alone, though the site makes
#: an unquoted title part of the address.
_BLOCK_TARGET = re.compile(
    r"""\(\s*(<[^>]+>|[^)\s]+)(?:\s+(?:"[^")]*"\s*|'[^')]*'\s*|(?:\\.|[^\\()]|\((?:\\.|[^\\()])*\))*))?\)"""
)

#: The second label of a full or collapsed reference link, ``[text][label]`` or
#: ``[label][]``, as Python-Markdown reads it after the first.
_REFERENCE_LABEL = ReferenceInlineProcessor.RE_LINK

#: A reference definition, ``[label]: target "title"``, as the site's Markdown
#: reads one.
_LINK_DEFINITION = ReferenceProcessor.RE
#: A definition's label alone on its line, whose target the site reads on the next.
_LABEL_ALONE = re.compile(r"^[ ]{0,3}\[[^\[\]]*\]:[ \t]*$")

#: Inline math, which the site reads right after code spans and before any
#: link, so a bracket inside it neither opens nor closes one.
_INLINE_MATH = re.compile(f"(?:{RE_SMART_DOLLAR_INLINE}|{RE_BRACKET_INLINE})")
#: What opens display math, which the site reads as a block of its own.
_DISPLAY_MATH = ("$$", "\\[", "\\begin{")
#: A block the site reads as one display formula, as pymdownx.arithmatex matches
#: one: from ``$$``, ``\[`` or ``\begin{...}`` at its start to ``$$``, ``\]``
#: or the matching ``\end{...}`` at its end.
_DISPLAY_FORMULA = re.compile(rf"(?s)^(?:{RE_DOLLAR_BLOCK}|{RE_BRACKET_BLOCK}|{RE_TEX_BLOCK})[ ]*$")
#: A plain inline link's destination: a target holding no space, quote,
#: bracket, angle bracket, parenthesis, backslash, backtick or dollar, then
#: perhaps a title in double quotes holding none of these but spaces and single
#: quotes, so the site and :data:`_BLOCK_TARGET` end it where this does.
_PLAIN_DESTINATION = re.compile(r'\(([^\s()<>\[\]\\"\'`$]+)(?: "[^"()<>\[\]\\`$\n]*")?\)')
#: A quote or list marker that opens a line, with the space after it.
_CONTAINER_MARKER = re.compile(r" {0,3}(?:>|(?:[*+-]|\d{1,9}[.)])(?= |$)) ?")

#: A backslash escape that decides whether a bracket opens a link or an image.
_BRACKET_ESCAPE = re.compile(r"\\[\\\[\]!]")

#: The site's inline link reader, whose getLink reads a destination, and a
#: title in it, as the site does. A converter's own reader puts back what an
#: earlier pass took only while it converts, so this one has none behind it:
#: the text it is given holds :data:`_TAKEN` in those places instead.
_SITE_LINK = LinkInlineProcessor(LINK_RE, SimpleNamespace(treeprocessors={}))
#: What stands, in the text the site's link pass reads, for each character of a
#: span an earlier pass took: a code span, a formula, an escape or a defined
#: full reference. Like the site's placeholder, it is no space, quote, bracket
#: or parenthesis.
_TAKEN = "\x1a"
#: A backslash escape, as the site's escape pass reads one.
_ESCAPE = re.compile(ESCAPE_RE, re.DOTALL | re.UNICODE)
#: The first word of a destination: up to a space.
_FIRST_WORD = re.compile(r"\S*")
#: How a quote is written in an address that holds it as a character.
_PERCENT_ENCODED = {"'": "%27", '"': "%22"}

#: An unordered or ordered list marker. Content indented under a list item is a
#: continuation of that item, not an indented code block.
_LIST_ITEM = re.compile(r"^ {0,3}(?:[-*+]|\d{1,9}[.)])(?:[ \t]|$)")

#: CommonMark's indentation threshold for an indented code block.
_CODE_INDENT = 4

#: A list item's marker as the site reads one: ``*``, ``+``, ``-``, or a number
#: and a period, then a space. ``1)`` starts no item there.
_ITEM_MARKER = re.compile(r"^[ \t]*(?:[*+-]|\d+\.)[ \t]+")
#: A thematic break, as the site reads one alone wherever it is, its tabs expanded.
_BREAK = HRProcessor.SEARCH_RE
#: A setext heading's underline, which the site reads only as a block's second line.
_SETEXT = re.compile(r"^(?:=+|-+) *$")
#: A block quote's marker, with the space after it, which the site drops.
_QUOTE_MARKER = re.compile(r"^ {0,3}> ?")
#: A line that starts with an HTML tag, whose name is read as Python's HTML
#: parser reads one, a processing instruction, a doctype or a CDATA section.
_HTML_START = re.compile(r"^ {0,3}(?:</?([A-Za-z][^\t\n\r\f />\x00]*)|<\?|<!(?i:doctype)|<!\[CDATA\[)")
#: The start tag of an element whose content a browser reads as text up to its
#: end tag or the page's: a ``<textarea>`` shows the paragraphs after it, link
#: targets and all.
_RAW_TEXT_ELEMENT = re.compile(
    r"<(?:plaintext|noembed|noframes|noscript|textarea|iframe|script|style|title|xmp)(?=[\t\n\f />]|$)", re.IGNORECASE
)
#: A code span as the site reads one in a block, scanned past backslash
#: escapes: an escaped backtick opens none, only a run as long as the opening
#: one closes it, and it may wrap onto the next line of its paragraph.
_CODE_SPAN = re.compile(r"\\.|(`+)(.+?)(?<!`)\1(?!`)", re.DOTALL)
#: A raw HTML element that shows its content as code.
_RAW_CODE = re.compile(r"<(?:code|pre)\b", re.IGNORECASE)
#: The row under a table's header: pipes, colons, dashes and spaces.
_TABLE_SEPARATOR = re.compile(r"^[ \t:-]*\|[ \t|:-]*$")

#: Elements whose contents a browser never shows the reader. Text inside these
#: is not evidence of anything.
_NON_VISIBLE_TAGS = frozenset({"script", "style", "template", "noscript", "head", "title"})

#: Runs of whitespace, which HTML collapses when it draws them.
_WHITESPACE = re.compile(r"\s+")

#: Words that name the absence of a decision.
_PLACEHOLDER_WORDS = frozenset({"pending", "placeholder", "todo", "tbd", "unknown"})
#: Punctuation that turns a leading placeholder into a marker, as in ``TODO:``.
#: A single hyphen needs space after it, so ``Unknown-variance`` stays a word.
_MARKER_PUNCTUATION = re.compile(r"^\s*(?:[:\u2014]|--|[-\u2013]\s)")
#: Elements that label or illustrate prose without being prose.
_NON_PROSE_TAGS = frozenset({"h1", "h2", "h3", "h4", "h5", "h6", "pre"})


@dataclass(frozen=True, slots=True)
class Content:
    """A line-preserving view of the publishable Markdown in a document.

    ``lines`` holds one entry per source line with unpublished spans blanked.
    ``hidden`` holds the indexes of lines that belong to an unpublished
    construct: a fenced block, an indented code block, or an HTML comment,
    *including the blank lines inside them*.

    That last detail is what makes the view safe to scan. A caller that ends a
    construct at a blank line -- a table body, say -- needs to distinguish a
    blank the author typed from a blank that merely sits inside a comment. Treat
    them alike and a comment containing an empty line silently swallows every
    row beneath it.
    """

    lines: tuple[str, ...]
    hidden: frozenset[int]

    def is_hidden(self, index: int) -> bool:
        """Whether line ``index`` belongs to an unpublished construct."""

        return index in self.hidden

    def ends_block(self, index: int) -> bool:
        """Whether line ``index`` is a blank line the author actually typed.

        Only these end a table or a paragraph. A blank line inside a comment or
        a fence is part of that construct and carries on through it.
        """

        return not self.lines[index].strip() and index not in self.hidden


def strip_line_comments(line: str, in_comment: bool, *, spans: bool = True) -> tuple[str, bool]:
    """Remove HTML comment spans from one line, carrying state across lines.

    Returns the visible remainder of ``line`` and whether a comment is still
    open when the line ends. Text on the same line as a comment's start or end
    is preserved, so ``| OUT | real <!-- aside --> |`` keeps its cell layout.
    A ``<!--`` in a code span that opens and closes on the line, as the page
    pairs one, is text; one in a span that crosses a line break still opens a
    comment here. ``spans`` false, for a line that may continue a span from
    the line above, makes every ``<!--`` open one: a backtick closing that
    span could otherwise pair with one inside a comment.
    """

    if not in_comment and "<!--" not in line:
        return line, False
    kept, in_comment = _comment_cuts(line, in_comment, spans)
    return "".join(line[begin:end] for begin, end in kept), in_comment


def _comment_cuts(line: str, in_comment: bool, spans: bool) -> tuple[list[tuple[int, int]], bool]:
    """The ``(start, end)`` of each part of *line* that :func:`strip_line_comments` keeps, and whether a comment is
    still open when the line ends."""

    output: list[tuple[int, int]] = []
    index = 0
    while index < len(line):
        if in_comment:
            end = line.find("-->", index)
            if end < 0:
                return output, True
            index = end + 3
            in_comment = False
            continue
        start = line.find("<!--", index)
        if start < 0:
            output.append((index, len(line)))
            break
        # A span or comment that starts before the `<!--` can only be a code span, and needs a backtick before it.
        # Backslash escapes are read past as the page reads them.
        before = line[index:start]
        span = (
            next((found for found in _PAGE_CODE_OR_COMMENT.finditer(line, index) if found[0][0] != "\\"), None)
            if spans and "`" in before
            else None
        )
        if span is not None and span.start() < start:
            output.append((index, span.end()))
            index = span.end()
            continue
        output.append((index, start))
        index = start + 4
        in_comment = True
    return output, in_comment


def _leaves_a_span_open(line: str, opened_in_comment: bool, in_comment: bool) -> bool:
    """Whether a backtick on ``line``, outside its comments, pairs with nothing there, so a code span may run on.

    The comments are cut out of the line itself, not of its visible text, where
    the text either side of one would join. A backtick a backslash escapes, as
    the page reads one, opens none. A span that opens with part of a longer run
    may run on too: the page tries the whole run first, which may pair with one
    on a later line.
    """

    start = 0
    if opened_in_comment:
        start = line.find("-->") + 3
        if start < 3:
            return False
    end = line.rfind("<!--") if in_comment else len(line)
    text = line[start:end]
    if any(found[1] and text.startswith("`", found.end(1)) for found in _PAGE_CODE_OR_COMMENT.finditer(text)):
        return True
    return "`" in _PAGE_CODE_OR_COMMENT.sub(lambda found: "" if found[0][0] == "\\" else " ", text)


def content(text: str) -> Content:
    """Return the publishable view of ``text``, recording what is hidden.

    Fenced code blocks, indented code blocks, and HTML comments are blanked.
    The result always has exactly as many lines as ``text``, so index ``i``
    still describes line ``i + 1`` of the source document. Unlike
    :func:`mask_fences_and_comments`, a fence that never closes stays open to
    the end, so no table or link after it counts (#201).
    """

    lines = text.splitlines()
    hidden: set[int] = set()
    masked = _mask_fences_and_comments(lines, hidden)
    masked = _mask_indented_code(masked, hidden)
    return Content(tuple(masked), frozenset(hidden))


def content_lines(text: str) -> list[str]:
    """Return ``text`` line by line with everything unpublished masked out."""

    return list(content(text).lines)


def link_targets(value: str, references: dict[str, str] | None = None) -> tuple[str, ...]:
    """Return the target of every link Python-Markdown reads in ``value``.

    Inline code is masked, not deleted, as the renderer reads it before links:
    a link shown as an example inside backticks is no link, while a label that
    is only code, ``[`Foo.bar`](foo.md)``, is still a label. Inline math is
    masked the same way, since the site reads it before links too. Brackets
    nest in a label and an escaped bracket is text. A reference link,
    ``[text][label]``, ``[label][]`` or ``[label]``, takes its target from
    ``references``, as :func:`link_definitions` reads them, and is no link
    without a definition; a definition shows no link itself. Angle-bracket
    targets are unwrapped, and images are not links.
    """

    return tuple(target for _, target in _links(value, references, INLINE_CODE, _INLINE_TARGET))


def _links(
    value: str,
    references: dict[str, str] | None,
    code: re.Pattern[str] = _CODE_SPAN,
    target: re.Pattern[str] = _BLOCK_TARGET,
    *,
    images: list[tuple[int, int, int, int, str]] | None = None,
    destinations: list[tuple[int, int, int]] | None = None,
    referenced: list[tuple[int, int, int, int, str]] | None = None,
) -> list[tuple[int, str]]:
    """Where each link :func:`link_targets` reads in ``value`` starts, and its target.

    :func:`_block_links` passes a block instead, whose code spans *code* and
    link destinations *target* find as the site does. :func:`link_targets`
    passes the patterns check has always read one line with. Each reference
    image read on the way goes to *images*, as :func:`reference_images` gives
    it, and only then are the site's image passes followed further: past what
    a link pass skipped, into a link's text, and giving way to a link those
    passes read first. Where each inline link starts, and where its
    destination stands, from the parenthesis after its text to the one closing
    it, goes to *destinations*. Each reference link, one in an inline link's
    text too, which the site reads before that link, goes to *referenced*, in
    the form *images* takes.
    """

    if _LINK_DEFINITION.match(value):
        return []
    references = references or {}
    # Code spans, then inline math, are read before any link. Brackets are
    # matched with escapes masked; a target keeps its escapes.
    code_masked = _INLINE_MATH.sub(_blank, code.sub(_blank_code, value))
    masked = _BRACKET_ESCAPE.sub(_blank, code_masked)
    closing = _closing_brackets(masked)
    links: list[tuple[int, str]] = []
    reading_images = images is not None

    def read_first(reference: re.Match[str], stop: int) -> bool:
        """Whether the second label an image's *reference* matched opens a link
        the site's reference or inline link pass reads before any image."""
        close = reference.end() - 1
        if target.match(code_masked, close + 1, stop):
            return True
        following = _REFERENCE_LABEL.match(masked, close + 1, stop)
        return following is not None and _WHITESPACE.sub(" ", (following.group(1) or reference.group(1)).lower()) in references

    # The block, then, while images are read, each link's text, which the
    # site reads for images too: a list, not recursion, so links nested
    # however deep are read.
    ranges = [(0, len(masked))]
    while ranges:
        begin, stop = ranges.pop()
        # Python-Markdown reads full and collapsed references, inline links and
        # shortcut references in that order, each in its own pass. A reference
        # pass skips what it reads without a definition: both labels of a full or
        # collapsed reference, the whole bracket pair of a shortcut one, so `[[1]]`
        # links nothing even with `[1]` defined. Neither pass starts at `![`.
        passed = spent = begin - 1
        start = masked.find("[", begin, stop)
        while start >= 0:
            close = closing.get(start)
            image = masked[start - 1 : start] == "!"
            link = None
            if close is not None:
                reference = (
                    _REFERENCE_LABEL.match(masked, close + 1, stop)
                    if start > passed or (image and reading_images)
                    else None
                )
                # A label is read only when needed: one nested a level deeper holds all the rest.
                full = (
                    _WHITESPACE.sub(" ", (reference.group(1) or masked[start + 1 : close]).lower()) if reference else None
                )
                inline = target.match(code_masked, close + 1, stop)
                if reference and full not in references and not image:
                    passed = reference.end() - 1
                if full in references:
                    if image and reading_images and read_first(reference, stop):
                        # The site still reads the first label alone as a shortcut image.
                        short = _WHITESPACE.sub(" ", masked[start + 1 : close].lower())
                        if short in references:
                            images.append((start - 1, start + 1, close, close + 1, references[short]))
                        start = masked.find("[", reference.start(1) - 1, stop)
                        continue
                    link = references[full], reference.end()
                elif inline is not None:
                    link = _unwrap_target(inline.group(1)), inline.end()
                elif (start > spent or (image and reading_images)) and (
                    short := _WHITESPACE.sub(" ", masked[start + 1 : close].lower())
                ) in references:
                    link = references[short], close + 1
                elif not image:
                    spent = max(spent, close)
            if link is None:
                start = masked.find("[", start + 1, stop)
                continue
            if not image:
                links.append((start, link[0]))
                if reading_images or (referenced is not None and inline is not None):
                    ranges.append((start + 1, close))
                if destinations is not None and inline is not None:
                    destinations.append((start, close + 1, inline.end()))
                if referenced is not None and inline is None:
                    referenced.append((start, start + 1, close, link[1], link[0]))
            elif reading_images and inline is None:
                images.append((start - 1, start + 1, close, link[1], link[0]))
            start = masked.find("[", link[1], stop)
    return links


def reference_images(value: str, references: dict[str, str]) -> list[tuple[int, int, int, int, str]]:
    """Each reference image the site reads in ``value``, a block, as
    ``(start, text_start, text_end, end, target)``: ``![text][label]``,
    ``![label][]`` or ``![label]`` whose label ``references`` defines, read
    as :func:`_block_links` reads links, without the block's quote markers,
    placed back in ``value`` and in the order they stand, so a rewrite can
    cut each to its text from the last."""

    return _references_placed(value, references, image=True)


def reference_links(value: str, references: dict[str, str]) -> list[tuple[int, int, int, int, str]]:
    """Each reference link the site reads in ``value``, a block, outside
    another reference link's text, as :func:`reference_images` gives each
    image: ``[text][label]``, ``[label][]`` or ``[label]`` whose label
    ``references`` defines."""

    return _references_placed(value, references, image=False)


def _references_placed(value: str, references: dict[str, str], *, image: bool) -> list[tuple[int, int, int, int, str]]:
    """The reference images, or else the reference links, in ``value``, as :func:`reference_images` gives them."""

    lines = value.split("\n")
    unquoted = [_unquoted(line)[0] for line in lines]
    # Where each line starts, in the block as read and in value, and the length of its markers.
    starts: list[tuple[int, int, int]] = []
    read = written = 0
    for line, content in zip(lines, unquoted):
        starts.append((read, written, len(line) - len(content)))
        read += len(content) + 1
        written += len(line) + 1

    def placed(offset: int) -> int:
        read_start, written_start, markers = starts[bisect.bisect_right(starts, (offset, len(value) + 1, 0)) - 1]
        return written_start + markers + offset - read_start

    found: list[tuple[int, int, int, int, str]] = []
    if image:
        _links("\n".join(unquoted), references, images=found)
    else:
        _links("\n".join(unquoted), references, referenced=found)
    # In the order they stand: an image in a link's text is read after the block.
    return sorted(
        (placed(start), placed(text_start), placed(text_end), placed(end), target)
        for start, text_start, text_end, end, target in found
    )


def _block_links(lines: list[str], references: dict[str, str]) -> list[tuple[int, int, str]]:
    """``(index, column, target)`` for each link the site reads in a block :func:`text_blocks` finds.

    The block's *lines* are read together without their quote markers, as the
    site reads a paragraph, so a link can wrap across them. *index* is the
    line it starts on, counted from the block's first, and *column* where its
    ``[`` stands on that line, quote markers included. A block the site reads
    as a display formula shows none.
    """

    if _display_formula(lines):
        return []
    unquoted = [_unquoted(line)[0] for line in lines]
    block = "\n".join(unquoted)
    # The site expands tabs before it reads a definition, which links nothing.
    if _LINK_DEFINITION.match(block.expandtabs(_CODE_INDENT)):
        return []
    found: list[tuple[int, int, str]] = []
    for begin, target in _links(block, references):
        index = block.count("\n", 0, begin)
        column = begin - block.rfind("\n", 0, begin) - 1 + len(lines[index]) - len(unquoted[index])
        found.append((index, column, target))
    return found


def _line_links(lines: list[str], references: dict[str, str]) -> list[tuple[int, int, str]]:
    """``(index, column, target)`` for each link a line of a block read alone finds, as
    check always read one, but one the site pairs a code span around on that
    line. A span the site pairs across lines leaves its links read (#325).
    Where a span from an earlier line closes on this one, the line's own pairing
    can put a link the site shows in a span; the block reading then finds it,
    marked wrapped. A block the site reads as a display formula shows none.
    *column* is where the link's ``[`` stands on its line."""

    if _display_formula(lines):
        return []
    found: list[tuple[int, int, str]] = []
    for index, line in enumerate(lines):
        code = [match.span() for match in _PAGE_CODE_OR_COMMENT.finditer(line) if match[1]]
        found.extend(
            (index, start, target)
            for start, target in _links(line, references, INLINE_CODE, _INLINE_TARGET)
            if not any(begin <= start < end for begin, end in code)
        )
    return found


def _link_label(line: str, column: int) -> str:
    """The label of the link whose ``[`` stands at *column* of *line*, as :func:`_line_links` places it, as written
    between its brackets, which close as :func:`_links` matches them, past code, math and escapes."""

    masked = _BRACKET_ESCAPE.sub(_blank, _INLINE_MATH.sub(_blank, INLINE_CODE.sub(_blank_code, line)))
    close = _closing_brackets(masked).get(column)
    return line[column + 1 : close].strip() if close is not None else ""


@dataclass(frozen=True, slots=True)
class _SiteLink:
    """An inline link whose destination the site reads past a quote in it,
    placed by offsets in the text :func:`_site_links` read."""

    #: Where its text opens and closes.
    start: int
    close: int
    #: Where its destination starts, after the parenthesis and any space, and
    #: where it ends as written: at the ')' that closes the parentheses opened
    #: in it on its line, or else where check ends it.
    begin: int
    written: int
    #: Where the address the site links stops: at the quote that opens its
    #: title, or, for a link that runs on, before the text's last two
    #: characters and any space before them.
    stop: int
    #: Where the site's link ends: after the parenthesis that closes it, or,
    #: for a link that runs on, before the text's last character.
    end: int
    #: Where check's reading of the link ends: after its parenthesis, or, where
    #: check reads no destination there, after its text.
    checked_end: int
    #: Where the destination's first word ends, as the site reads it, and the
    #: quotes in that word, in order.
    word: int
    quotes: str
    #: The first quote in the destination, after which the site counts its
    #: parentheses otherwise.
    quote: int
    #: Whether the quotes in the destination's first word make the site read
    #: the link otherwise, rather than a '(' in a title after a space.
    quoted: bool
    #: Whether the site's title opens at a quote in that word.
    titled: bool
    #: Whether the site runs the link on to the end of its text.
    runs_on: bool
    #: The target check reads.
    checked: str


def _quote_in_parentheses(value: str) -> bool:
    """Whether a link's parentheses in ``value`` may hold a quote the site
    reads: one before the ')' that closes them, or a code span, formula or
    comment, which may hide that ')'. A backslash before anything but a
    quote, which the site does not escape, hides the character after it."""

    start = value.find("](")
    while start >= 0:
        depth, at = 0, start + 2
        while at < len(value):
            character = value[at]
            if character in "'\"`$" or (character == "<" and value.startswith("<!--", at)):
                return True
            if character == "\\" and value[at + 1 : at + 2] not in ("'", '"'):
                at += 1
            elif character == "(":
                depth += 1
            elif character == ")":
                if not depth:
                    break
                depth -= 1
            at += 1
        else:
            # Each later link's parentheses hold no more of the text than these did.
            return False
        start = value.find("](", start + 2)
    return False


def _site_links(value: str, references: Collection[str]) -> list[_SiteLink]:
    """Each inline link in ``value``, a text the site's link pass reads as one,
    whose destination the site's getLink reads past a quote; *references* are
    the labels the page defines.

    A quote in the destination's first word opens a title, so the address
    stops at that quote, and the title may run on over the text after the
    link, to the first ')' that follows a later quote of its kind, spaces
    aside; such a link counts when, without the quotes in that word, the site
    would read it otherwise. Or a '(' after a quote, in the destination or a
    title, keeps the link open to the end of its text: the site links all of
    it but the last two characters, drops the first of those and shows the
    last. A title after a space, outside that word, counts only so.
    """

    if not _quote_in_parentheses(value):
        return []
    site = _site_text(value, references)
    code_masked = _INLINE_MATH.sub(_blank, _CODE_SPAN.sub(_blank_code, value))
    closing = _closing_brackets(site)
    found: list[_SiteLink] = []
    # The link pass reads each bracket left to right, past the links it makes;
    # an image's is the image pass's, after it.
    start = site.find("[")
    while start >= 0:
        close = closing.get(start)
        handled = False
        if close is not None and site[start - 1 : start] != "!":
            href, title, end, handled = _SITE_LINK.getLink(site, close + 1)
        if not handled:
            start = site.find("[", start + 1)
            continue
        opening = _SITE_LINK.RE_LINK.match(site, close + 1)
        begin = opening.end()
        # getLink ends a link that never closes at -1, before the text's last
        # character, once a '(' after a quote took the count of parentheses it
        # would close at to nothing.
        runs_on = title is None and end < 0
        if runs_on:
            end = len(site) - 1
        stop = begin + len(href)
        quotes = [at for at in (site.find("'", begin), site.find('"', begin)) if at >= 0]
        if not opening.group(1) and (runs_on or title is not None) and quotes:
            # Check reads the link on its line, as a line read alone does, or
            # wrapped, as the block reading does, or reads no destination.
            line = site.find("\n", close)
            reader = (
                _INLINE_TARGET.match(code_masked, close + 1, len(site) if line < 0 else line)
                if "\n" not in site[start:close]
                else None
            ) or _BLOCK_TARGET.match(code_masked, close + 1)
            checked_end = reader.end() if reader else close + 1
            # The destination as written runs to the ')' that closes the
            # parentheses opened in it on its line, past any title quoted after
            # a space, or else to where check ends it, and its first word to a
            # space.
            written, depth, line_end = begin, 0, site.find("\n", begin)
            if line_end < 0:
                line_end = len(site)
            while written < line_end and (site[written] != ")" or depth):
                title = site.find(site[written], written + 1, line_end) if site[written] in "'\"" else -1
                if title > 0 and site[written - 1] in " \t":
                    written = title + 1
                    continue
                depth += {"(": 1, ")": -1}.get(site[written], 0)
                written += 1
            if site[written : written + 1] != ")" and checked_end > close + 1:
                written = checked_end - 1
            word = _FIRST_WORD.match(site, begin, written).end()
            quote = min(quotes)
            # A quote past that word opens a title, whose '(' keeps a link the
            # site runs on open; with no quote in the destination, nothing in
            # it does.
            titled_on = runs_on and any(character in "'\"" for character in site[word:written])
            quoted, misread = False, titled_on
            if quote < word:
                # The quotes in that word make the difference only if the site,
                # without them, would read the link otherwise. If it still runs
                # the link on, a title past that word does, if any, and else the
                # '(' after those quotes, which the destination leaves open.
                without = site[:begin] + re.sub("['\"]", _TAKEN, site[begin:word]) + site[word:]
                other, other_title, other_end, other_handled = _SITE_LINK.getLink(without, close + 1)
                still = other_title is None and other_end < 0
                if still:
                    other_end = len(site) - 1
                quoted = not other_handled or other_end != end or begin + len(other) != stop
                quoted = quoted or (still and not titled_on)
                misread = quoted or titled_on
            if misread:
                found.append(
                    _SiteLink(
                        start=start,
                        close=close,
                        begin=begin,
                        written=written,
                        stop=stop,
                        end=end,
                        checked_end=checked_end,
                        word=word,
                        quotes="".join(character for character in site[begin:word] if character in "'\""),
                        quote=quote,
                        quoted=quoted,
                        titled=not runs_on and len(site) - len(site[stop:].lstrip()) < word,
                        runs_on=runs_on,
                        checked=_unwrap_target(reader.group(1)) if reader else "",
                    )
                )
        start = site.find("[", end)
    return found


def _site_text(value: str, references: Collection[str]) -> str:
    """``value`` as the site's link pass reads it: each span an earlier pass
    takes, a code span, a formula, an escape or a full reference with a
    definition, is :data:`_TAKEN` throughout, so every offset stays."""

    def taken(match: re.Match[str]) -> str:
        return _TAKEN * len(match.group(0))

    text = _INLINE_MATH.sub(taken, _CODE_SPAN.sub(lambda match: taken(match) if match[1] else match[0], value))
    # An escape of a character the site does not escape keeps both characters.
    escaped = _converter().ESCAPED_CHARS
    text = _ESCAPE.sub(lambda match: taken(match) if match[1] in escaped else match[0], text)
    # A full or collapsed reference is taken only with a definition; one
    # without is passed over whole, as the site's reference pass does.
    closing = _closing_brackets(text)
    start = text.find("[")
    while start >= 0:
        close = closing.get(start)
        label = None if close is None or text[start - 1 : start] == "!" else _REFERENCE_LABEL.match(text, close + 1)
        if label is None:
            start = text.find("[", start + 1)
            continue
        if _WHITESPACE.sub(" ", (label.group(1) or text[start + 1 : close]).lower()) in references:
            text = text[:start] + _TAKEN * (label.end() - start) + text[label.end() :]
        start = text.find("[", label.end())
    return text


def _display_formula(lines: list[str]) -> bool:
    """Whether the site reads a block :func:`text_blocks` finds, *lines*, as one
    display formula, whose brackets are TeX: without its first line's quote and
    list markers and its other lines' quote markers, the whole block is one, as
    in ``$$D[\\alpha, \\beta](n)$$``."""

    first = lines[0]
    while (marker := _QUOTE_MARKER.match(first) or _ITEM_MARKER.match(first)) is not None:
        first = first[marker.end() :]
    block = "\n".join([first, *(_unquoted(line)[0] for line in lines[1:])])
    # The site expands tabs first, so a tab after the closing delimiter is a space.
    return _DISPLAY_FORMULA.match(block.expandtabs(_CODE_INDENT)) is not None


def link_definitions(lines: list[str], *, alone: bool = False) -> dict[str, str]:
    """Return the target of each reference definition in ``lines``, by label.

    ``lines`` are masked as :func:`mask_code_and_comments` or
    :func:`content_lines` leave them, so a definition in code or a comment does
    not count. A definition counts on a line of its own, or, where its label
    stands alone, with its target on the next line, as the site reads one. Its
    label is matched without regard to case. A later definition of a label
    replaces an earlier one, as the site's Markdown reads them. With *alone*,
    only one on a line of its own counts, as a line read alone finds it: the
    lines :func:`_line_links` reads take those, as check always read them, so
    a link only a target on the next line defines is wrapped (#325).
    """

    references: dict[str, str] = {}
    # The site reads no definition on a line one above took for its target or title.
    taken = 0
    for index, line in enumerate(lines):
        if index < taken:
            continue
        definition = _LINK_DEFINITION.match(line)
        if definition is None and not alone and _LABEL_ALONE.match(line):
            definition = _definition_at(lines[index : index + 3], 0)
        if definition is not None:
            references[definition.group(1).strip().lower()] = definition.group(2).lstrip("<").rstrip(">")
            taken = index + definition.group(0).count("\n") + 1
    return references


def _closing_brackets(text: str) -> dict[int, int]:
    """Map the index of each ``[`` in ``text`` to that of the ``]`` closing it."""

    closing: dict[int, int] = {}
    opened: list[int] = []
    for index, character in enumerate(text):
        if character == "[":
            opened.append(index)
        elif character == "]" and opened:
            closing[opened.pop()] = index
    return closing


def _blank(match: re.Match[str]) -> str:
    return " " * len(match.group(0))


def _blank_code(match: re.Match[str]) -> str:
    # A match without a backtick run is an escape, which stays.
    return _blank(match) if match.group(1) else match.group(0)


def text_blocks(lines: list[str]) -> list[tuple[int, int]]:
    """Return ``(start, stop)`` for each run of ``lines`` the site reads as one block.

    ``lines`` are masked, so a hidden line ends a block as a blank one does. A
    paragraph or a list item runs on over the lines below it, so a link or a
    code span can wrap from one line to the next. A list marker starts a new
    item in a list, even on a lazy line below a quote in one; in a paragraph
    the site reads it as text. A quote starts a new block, and its lines are
    read by these same rules without their markers, so a bare ``>`` ends one.
    A heading, which on the site is any line that starts with ``#``, a
    thematic break, a setext underline below a block's first line, a line
    outside a quote that starts raw HTML, a reference definition over all its
    lines and each row of a table are read alone, and so is each line of
    indented code the mask leaves below one of them. So is a ``#`` heading
    indented up to three spaces, as the loader has always read one, a line
    that starts with a block-level closing tag, and one that starts with a
    block-level element closed on that line, such as ``<div>See</div>``, or a
    void one, such as ``<hr/>``. The site keeps the heading in the paragraph,
    the closing tag where it closes no raw HTML, and the text after the
    element, so a link that wraps onto or off such a line goes unread.
    """

    blocks: list[tuple[int, int]] = []
    start: int | None = None
    # Since the last blank line, the quote markers of the quote the lines are
    # in, which takes in lazy lines below it, and of the list, if any.
    quoted = 0
    listed: int | None = None
    table = False
    index = 0
    while index < len(lines):
        line = lines[index]
        content, markers = _unquoted(line)
        if start is not None and markers > quoted:
            # A deeper quote starts a block of its own.
            blocks.append((start, index))
            start = None
        quoted = max(quoted, markers)
        if not content.strip():
            if start is not None:
                blocks.append((start, index))
                start = None
            if not line.strip():
                quoted, listed = 0, None
            table = False
            index += 1
            continue
        # A table's header holds a pipe, as does the row under it.
        if start == index - 1 and "|" in lines[start] and _TABLE_SEPARATOR.match(content):
            table = True
        span = 0
        if _read_alone(content, line, start == index - 1):
            # The site reads these before any list, and an unquoted one before
            # any quote, so it ends them.
            span, listed = 1, None
            if not markers:
                quoted = 0
        elif table:
            span = 1
        elif content.lstrip(" ").startswith("["):
            span = _definition_span(lines[index : index + 3], quoted)
        # A list marker starts an item of the list these lines are in, at its
        # quote depth or, on a line with fewer markers, lazily.
        item = _ITEM_MARKER.match(content) and listed is not None and markers <= listed
        if start is None and listed is None and index and lines[index - 1].strip() and _indent(content) >= _CODE_INDENT:
            # Indented code right below a line read alone or a quote's bare
            # line, which the mask leaves: read a line at a time, as before.
            span = 1
        if start is not None and (span or item):
            blocks.append((start, index))
            start = None
        if span:
            blocks.append((index, index + span))
            index += span
            continue
        if start is None:
            if item:
                # A new item of the list ends a quote in the item above it.
                quoted = listed
            start = index
            if _ITEM_MARKER.match(content) and not item:
                listed = quoted
        index += 1
    if start is not None:
        blocks.append((start, len(lines)))
    return blocks


def _unquoted(line: str) -> tuple[str, int]:
    """*line* without its quote markers, and how many it had."""

    count = 0
    while marker := _QUOTE_MARKER.match(line):
        line = line[marker.end() :]
        count += 1
    return line, count


def _read_alone(content: str, line: str, second: bool) -> bool:
    """Whether the site reads *line*, *content* once unquoted, before any list, definition or paragraph.

    An underline only counts as a block's *second* line.
    """

    return bool(
        content.startswith("#")
        or HEADING.match(content)
        or _BREAK.match(content.expandtabs(_CODE_INDENT))
        or _raw_html(line)
        or (second and _SETEXT.match(content))
    )


def _raw_html(line: str) -> bool:
    """Whether the site reads *line* as the start of raw HTML: a tag only starts it if block-level."""

    start = _HTML_START.match(line)
    return start is not None and (start[1] is None or _converter().is_block_level(start[1]))


def _definition_span(lines: list[str], depth: int) -> int:
    """How many of *lines* a reference definition on the first spans, or 0 if none starts there."""

    definition = _definition_at(lines, depth)
    return definition.group(0).count("\n") + 1 if definition else 0


def _definition_at(lines: list[str], depth: int) -> re.Match[str] | None:
    """The reference definition on the first of *lines*, read without quote markers, or None.

    The site reads one over up to three lines, *depth* quote markers in: its
    label, its target and its title. It reads a deeper quote and each line
    :func:`_read_alone` names first, so a definition never runs into one.
    """

    contents: list[str] = []
    for line in lines:
        content, markers = _unquoted(line)
        if contents and (not content.strip() or markers > depth or _read_alone(content, line, len(contents) == 1)):
            break
        contents.append(content)
    # The site expands tabs before it reads a definition.
    return _LINK_DEFINITION.match("\n".join(contents).expandtabs(_CODE_INDENT))


def markdown_links(text: str) -> list[tuple[int, int, str, bool]]:
    """Return ``(line number, column, target, wrapped)`` for every visible link in ``text``.

    Links are read a block at a time, as :func:`text_blocks` finds them, so a
    link whose text wraps onto the next line of its paragraph is found, on the
    line it starts on. Each link a line read alone finds, as check always read
    one, is kept, even one the site shows as a definition's target or in a code
    span it pairs across lines, but not one it pairs a span around on the line. A
    link the block reading finds is taken for one of those with its target, on
    the line it starts on or, failing that, anywhere in the block, as for a
    full reference whose label is on a later line. A link left over is
    *wrapped*: its text wraps, its definition's target is on the line after the
    label, or the site's reading of code spans across lines or past an escaped
    backtick shows it. A reference link takes the target of its definition
    anywhere in ``text``. *column* is where the link's ``[`` stands on its line
    as written, as :func:`_written_column` counts it.
    """

    written = text.splitlines()
    lines = content_lines(text)
    references, line_references = link_definitions(lines), link_definitions(lines, alone=True)
    links: list[tuple[int, int, str, bool]] = []
    for start, stop in text_blocks(lines):
        alone = [(start + index, *link) for index, *link in _line_links(lines[start:stop], line_references)]
        whole = [(start + index, *link) for index, *link in _block_links(lines[start:stop], references)]
        # Paired by line and target, whatever their columns.
        read_alone = Counter((line, target) for line, _, target in alone)
        read_whole = Counter((line, target) for line, _, target in whole)
        unpaired = read_whole - read_alone
        spare = Counter(target for _, target in (read_alone - read_whole).elements())
        wrapped: list[tuple[int, int, str]] = []
        for index, column, target in whole:
            if unpaired[(index, target)]:
                unpaired[(index, target)] -= 1
                if spare[target]:
                    spare[target] -= 1
                else:
                    wrapped.append((index, column, target))
        found = [(*link, False) for link in alone] + [(*link, True) for link in wrapped]
        for index, column, target, wraps in sorted(found, key=lambda link: link[0]):
            links.append((index + 1, _written_column(written[index], lines[index], column), target, wraps))
    return links


def _written_column(written: str, shown: str, column: int) -> int:
    """*column* of *shown*, a line with its HTML comments cut out, as :func:`content_lines` and
    :func:`mask_code_and_comments` cut them, as a column of *written*, the line as the page writes it."""

    if written == shown:
        return column
    # A comment opened on an earlier line may close on this one, and a '<!--' in a code span may stay: the cut that
    # gives the line as shown says where each of its parts stands.
    for opened, spans in ((False, True), (False, False), (True, True), (True, False)):
        kept, _ = _comment_cuts(written, opened, spans)
        if "".join(written[begin:end] for begin, end in kept) == shown:
            left = column
            for begin, end in kept:
                if left < end - begin:
                    return begin + left
                left -= end - begin
    return column


@dataclass(frozen=True, slots=True)
class QuotedDestination:
    """A link whose destination holds a quote that makes the site read it
    otherwise than check does, as :func:`quoted_destinations` finds it."""

    #: The line the link starts on.
    line: int
    #: Its text and its destination, as written, and the target check reads.
    text: str
    destination: str
    target: str
    #: Where in the destination its first quote stands.
    quote: int
    #: Whether the quotes in the destination's first word make the site read
    #: the link otherwise, rather than a '(' in a title after a space.
    quoted: bool
    #: Whether the site's title opens at a quote in that word; if not, the
    #: address the site links runs on past the parenthesis check ends it at.
    titled: bool
    #: The quotes in the destination's first word, as the site reads them, and
    #: what follows that word in the destination, as written.
    quotes: str
    rest: str
    #: The address the site links: up to the quote that opens its title, or,
    #: for a link the site runs on to the end of its text, up to the last two
    #: characters of that text.
    href: str
    #: The last line the site's link takes in past where check ends it, or 0.
    through: int
    #: The text and target of each link check reads that the site's link takes in.
    hidden: tuple[tuple[str, str], ...]
    #: For a link the site runs on to the end of its text, that text's last
    #: character, which the site shows after the link; otherwise empty.
    after: str

    @property
    def warning(self) -> str:
        """What check and render say about the link: what the site shows, and the fix."""

        # A long address is named by its last part before the quote.
        scheme = self.destination.find("://")
        cut = max(self.destination.rfind("/", 0, self.quote), self.destination.rfind("#", 0, self.quote))

        def shown(address: str) -> str:
            return "…" + address[cut:] if 0 <= scheme < cut - 2 else address

        link = f"[{self.text}]({shown(self.destination)})"
        names = [f"[{text}]" for text, _ in self.hidden]
        listed = ", ".join(names[:-1]) + " and " + names[-1] if len(names) > 1 else "".join(names)
        hiding = f", hiding the link{'s' if len(names) > 1 else ''} {listed}" if names else ""
        if self.quoted:
            # Only the address's quotes count; a title after it keeps its own.
            kinds = [kind for kind in "'\"" if kind in self.quotes]
            title = re.fullmatch(r"'[^']*'|\"[^\"]*\"", self.rest)
            within = " in that address" if title else " before the space" if self.rest else ""
            if len(kinds) > 1:
                encoded = f"each '{within} as %27 and each \" as %22"
            else:
                quotes = "the quote" if self.quotes.count(kinds[0]) == 1 else "each quote"
                encoded = f"{quotes}{within} as {_PERCENT_ENCODED[kinds[0]]}"
            # The site reads <…> as a whole destination, or before one quoted title.
            fix = (
                f"put the destination in <…>, or write {encoded}"
                if not self.rest
                else f"put the address before the title in <…>, or write {encoded}"
                if title
                else f"write {encoded}"
            )
        else:
            # Escaping the '(' would leave the title open to the ')', in the address.
            fix = "end the title with its quote right before the ')'"
        if self.after:
            where = "after the quote in the destination" if self.quoted else "in the title"
            shows = (
                f"runs that link on the site to the end of its text, on line {self.through}, taking that text into "
                f"its address{hiding}"
                if self.through
                else f"makes the site link {shown(self.href)}"
                + ("" if self.after.isspace() else f" and show a {self.after!r} after it")
            )
            return f"line {self.line}: a '(' {where} of {link} {shows}; {fix}"
        href = shown(self.href) if self.href else "this page"
        if not self.titled:
            return (
                f"line {self.line}: a quote in the destination of {link} makes the site read on past its ')', so it "
                f"links {href} and takes the text to line {self.through} into that link{hiding}; {fix}"
            )
        title = f" and shows the text to line {self.through} as that link's title{hiding}" if self.through else ""
        return (
            f"line {self.line}: a quote in the destination of {link} opens a title on the site, so it links "
            f"{href}{title}; {fix}"
        )


def quoted_destinations(text: str, *, breaks: Collection[int] = ()) -> list[QuotedDestination]:
    """Each link in ``text``, a page as an author wrote it, whose destination
    holds a quote that makes the site read it otherwise than check does, as
    :func:`_site_links` finds one in each text the site's own block reader
    leaves for its link pass, in the page render publishes. Render sets its
    own raw HTML on each line of that page in *breaks*, which ends any
    paragraph or list there. Each link is named by the line the author wrote
    it on.

    Check keeps reading each link a line read alone finds (#325), so these
    are what it warns about: the address the site links, and the links the
    site takes into a title or an address, which the page does not show.
    """

    # Most pages hold no link whose parentheses may hold a quote at all.
    if not _quote_in_parentheses(text):
        return []
    # A run of q's longer than any in the page.
    run = "q" * (1 + max(map(len, re.findall("q+", text)), default=0))
    page = _published(text, breaks, run)
    root, references = _site_reading(page)
    mark = re.compile(f"{run}(\\d+){run}")
    definitions = link_definitions(content_lines(mark.sub("", page)))
    found: list[QuotedDestination] = []
    for element in root.iter():
        # The inline pass reads the text of each element below the tree's top, and each tail.
        for value in (None if element is root else element.text, element.tail):
            if not value or isinstance(value, AtomicString):
                continue
            # A fenced block glued into the text stands there for the site's link pass; it shows as an ellipsis.
            value = HTML_PLACEHOLDER_RE.sub("…", value)
            # Where each mark stood once the marks are gone, and its line.
            anchors: list[tuple[int, int]] = []
            removed = 0
            for match in mark.finditer(value):
                anchors.append((match.start() - removed, int(match[1])))
                removed += len(match[0])
            # A link with no mark, which only a comment render drops makes, has no line to be named by.
            if anchors:
                found += _quoted_in(mark.sub("", value), anchors, references, definitions)
    return found


def _published(text: str, breaks: Collection[int], run: str = "") -> str:
    """The page MkDocs reads for ``text``, a page as an author wrote it: the
    page render publishes, without its header, which MkDocs takes off as
    frontmatter, and with render's own raw HTML on each of its lines in
    *breaks*. With a *run*, a mark after each link's '(' holds the line it
    was written on between two of it, so each text the site reads tells where
    it was written, past the comments render drops."""

    def mark(index: int) -> str:
        # A whole number of tab stops long, so each tab after it keeps its stop
        # when the site expands it, once render has dropped the comments.
        digits = str(index)
        return run + "0" * (-(2 * len(run) + len(digits)) % _CODE_INDENT) + digits + run

    # Right after the '(', a mark leaves whole any tag or comment that starts there.
    marked = "\n".join(
        line.replace("](", f"]({mark(index)}") if run else line for index, line in enumerate(text.splitlines())
    )
    page = published_page(marked).removeprefix(PAGE_HEADER).split("\n")
    return "\n".join("<div></div>" if index in breaks else line for index, line in enumerate(page))


def _quoted_in(
    value: str, anchors: list[tuple[int, int]], references: Collection[str], definitions: dict[str, str]
) -> list[QuotedDestination]:
    """:func:`quoted_destinations` in ``value``, a text the site's link pass
    reads as one, where each of *anchors*, ``(offset, line)``, says which
    line of the page, from 0, the text at that offset was written on;
    *references* are the labels the site reads definitions for, and
    *definitions* the targets check reads."""

    links = _site_links(value, references)
    if not links:
        return []

    def line(at: int, *, after: bool = False) -> int:
        # The lines between it and the nearest mark before it, or with *after* the nearest after it, as a link's
        # own mark after its '(' is, or else the nearest on the other side.
        before = [anchor for anchor in anchors if anchor[0] <= at]
        later = [anchor for anchor in anchors if anchor[0] >= at]
        offset, number = later[0] if (after and later) or not before else before[-1]
        return number + 1 + value.count("\n", offset, at) - value.count("\n", at, offset)

    closing = _closing_brackets(
        _BRACKET_ESCAPE.sub(_blank, _INLINE_MATH.sub(_blank, _CODE_SPAN.sub(_blank_code, value)))
    )
    read = _links(value, definitions)
    return [
        QuotedDestination(
            line=line(link.start, after=True),
            text=_WHITESPACE.sub(" ", value[link.start + 1 : link.close]),
            destination=_WHITESPACE.sub(" ", value[link.begin : link.written].rstrip()),
            target=link.checked,
            quote=len(_WHITESPACE.sub(" ", value[link.begin : link.quote])),
            quoted=link.quoted,
            titled=link.titled,
            quotes=link.quotes,
            rest=_WHITESPACE.sub(" ", value[link.word : link.written]).strip(),
            href=_WHITESPACE.sub(" ", value[link.begin : link.stop]),
            # Past the destination as written, not only past check's reading, which ends at its first ')';
            # a link the site runs on takes text only into its address.
            through=(
                line(link.end - 1)
                if (link.stop if link.runs_on else link.end) > max(link.checked_end, link.written + 1)
                else 0
            ),
            hidden=tuple(
                (_WHITESPACE.sub(" ", value[start + 1 : closing.get(start, start)]), target)
                for start, target in read
                if link.checked_end <= start < link.end
            ),
            after=value[link.end] if link.runs_on else "",
        )
        for link in links
    ]


def _site_reading(text: str) -> tuple[Element, set[str]]:
    """The tree the site's converter builds from the page ``text`` before its
    first tree processor, the inline pass, reads any of it, and the labels of
    the reference definitions it read. A page the converter fails on, as one
    nested deeper than it reads, gets an empty tree, so no warning stops
    check or render (#325)."""

    converter = _converter()
    converter.reset()
    try:
        lines = text.split("\n")
        for preprocessor in converter.preprocessors:
            lines = preprocessor.run(lines)
        root = converter.parser.parseDocument(lines).getroot()
    except Exception:
        # As in render_html: a converter that failed midway reads nothing right after.
        _converter.cache_clear()
        return Element("div"), set()
    return root, set(converter.references)


def link_destinations(text: str) -> list[tuple[int, int]]:
    """Where in ``text`` each plain inline link's target stands, as ``(start,
    end)`` offsets, in the order they stand: targets the site surely reads as
    links' and shows nowhere.

    A link is plain when it is written on one line, ``[text](target)`` or
    ``[text](target "title")``, as :data:`_PLAIN_DESTINATION` reads them; its
    text holds no bracket or backslash outside math and code; and it stands
    neither inside another bracket nor right after a ``]``, where a label
    defined anywhere on the page would make it a reference's. Its lines up to
    the blank ones around them must each be plain too, as :func:`_plain_line`
    reads one. ``text`` must hold no raw HTML block, no fence opened in a quote
    or list, since a quote holds the blocks after it across blank lines, and no
    element whose content a browser reads as text, such as ``<textarea>``.
    Links are read a block at a time, as :func:`markdown_links` reads them.
    """

    plain = text.splitlines()
    lines = content_lines(text)
    if (
        any(_raw_html(line) for line in lines)
        or any(_container_content(line) != line and FENCE.match(_container_content(line)) for line in plain)
        or _RAW_TEXT_ELEMENT.search(text)
    ):
        return []
    references = link_definitions(lines)
    # Each run of lines between blank ones, where the site may read a paragraph
    # however text_blocks reads it, and whether it keeps every target in it.
    doubtful = [False] * len(plain)
    index = 0
    while index < len(plain):
        stop = index
        while stop < len(plain) and plain[stop].strip():
            stop += 1
        doubtful[index:stop] = [not all(map(_plain_line, plain[index:stop]))] * (stop - index)
        index = stop + 1
    # Where each line starts in text.
    starts = [0]
    for line in text.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    found: list[tuple[int, int]] = []
    for first, stop in text_blocks(lines):
        if doubtful[first]:
            continue
        # The block's lines without their quote markers, as _block_links reads them.
        unquoted = [_unquoted(line) for line in plain[first:stop]]
        block = "\n".join(content for content, _ in unquoted)
        # Code spans, then inline math, are blanked as the site reads them first.
        shown = _INLINE_MATH.sub(_blank, _CODE_SPAN.sub(_blank_code, block))
        # Where each line starts in the block and in text.
        read, written = [0], []
        for index, (content, _) in enumerate(unquoted, first):
            read.append(read[-1] + len(content) + 1)
            written.append(starts[index] + len(plain[index]) - len(content))

        def placed(offset: int) -> int:
            index = bisect.bisect_right(read, offset) - 1
            return written[index] + offset - read[index]

        destinations: list[tuple[int, int, int]] = []
        _links(block, references, destinations=destinations)
        for begin, opening, end in destinations:
            before = shown[:begin]
            escaped = _BRACKET_ESCAPE.sub(_blank, before)
            destination = _PLAIN_DESTINATION.fullmatch(block, opening, end)
            if (
                destination is not None
                and not {"[", "]", "\\"} & set(shown[begin + 1 : opening - 1])
                and escaped.count("[") == len(_closing_brackets(escaped))
                and not before.endswith("]")
                and not (before[-1:].isspace() and before[:-1].endswith("]"))
            ):
                found.append((placed(destination.start(1)), placed(destination.end(1))))
    return found


def _plain_line(line: str) -> bool:
    """Whether the site reads each link on *line* and on the lines up to the
    blank ones around it as :func:`link_destinations` does, however it splits
    them into blocks.

    *line* holds no ``|``, which may start a table, even in code or math, nor a
    control character, nor ``<`` outside code and math, which may open raw
    HTML; once its quote and list markers are read, it opens no display math or
    fence and is indented less than four spaces; it does not end in ``]``;
    every code span, formula and bracket on it closes there, a code span on
    every backtick of the run it opens at, no formula spans a code span, which
    the site reads first and leaves no formula across, and every link's
    destination is plain.
    """

    content = _container_content(line)
    code = _CODE_SPAN.sub(_blank_code, line)
    shown = _INLINE_MATH.sub(_blank, code)
    escaped = _BRACKET_ESCAPE.sub(_blank, shown)
    return not (
        any(character == "|" or character < " " for character in line)
        or content.lstrip(" ").startswith(_DISPLAY_MATH)
        or FENCE.match(content)
        or _indent(content) >= _CODE_INDENT
        or line.rstrip().endswith("]")
        or any(mark in shown for mark in ("`", "$", "\\(", "<"))
        or any(span[1] and line[span.end(1) : span.end(1) + 1] == "`" for span in _CODE_SPAN.finditer(line))
        or any(formula.group() != line[formula.start() : formula.end()] for formula in _INLINE_MATH.finditer(code))
        or escaped.count("[") != len(_closing_brackets(escaped))
        or any(not _PLAIN_DESTINATION.match(line, close.end() - 1) for close in re.finditer(r"\]\(", shown))
    )


def _container_content(line: str) -> str:
    """*line* without its quote and list markers."""

    content = line
    while (marker := _CONTAINER_MARKER.match(content)) is not None:
        content = content[marker.end() :]
    return content


@dataclass(frozen=True, slots=True)
class Retargeted:
    """A page's text after :func:`retarget_links`, and what it could not retarget or left as written."""

    text: str
    #: ``(line number, destination)`` for each link that still names its old destination: the site shows it, or the
    #: graph's readers count it, but its place could not take the new one without changing what the page shows or
    #: what the graph reads, or went back with a place beside it that could not, or the site shows no link there. The
    #: line is the one its destination is written on: its place's, or, for a link only the graph's readers count, that
    #: of each place they read it from, a definition's among them, or else its own.
    stale: tuple[tuple[int, str], ...]
    #: ``(line number, destination)`` for each destination no reader counts, in a code span, math, a comment, an
    #: image or raw HTML, that the caller would retarget. It stays as written.
    uncounted: tuple[tuple[int, str], ...]
    #: Empty: :func:`retarget_links` rewrites only a place the site shows a link from. Kept until the graph reads links
    #: as the site does (0.9.0), for callers that name each place rewritten that the page shows no link from.
    unshown: tuple[tuple[int, str], ...]


#: A line's quote and list markers and a reference definition's label, up to its colon.
_DEFINITION_LABEL = r"[ \t>]*(?:(?:[-*+]|\d{1,9}[.)])[ \t][ \t>]*)*\[[^\]\n]*\]:"
#: Blanks, and past each line break among them the quote markers and blanks after it, while the next line is
#: neither one of spaces and tabs alone or of quote markers and blanks alone, which ends the paragraph or puts a quote
#: marker into the destination, nor one that starts a reference definition. A line of no-break spaces alone is neither.
_PAST_BREAK = (
    r"[^\S\n]*(?:\n(?!(?:[ \t]*+|[^\S\n]*+(?:>[^\S\n]*+)++)(?:\n|$)"
    rf"|{_DEFINITION_LABEL})[^\S\n]*(?:>[^\S\n]*)*)*+"
)
#: Where a destination stands in a page, read loosely, so that one no reader counts can be named: an inline link's
#: or image's, past what :data:`_PAST_BREAK` skips after its '('; a reference definition's, past any quote and list
#: markers, maybe on the next line past its quote markers, but there only with nothing after it on that line but a
#: title or a comment, as below a label alone on its line that the next line's definition does not give a
#: destination; or a raw HTML ``href`` or ``src``. It reads a page as :func:`published_lines` writes it, each line
#: break a ``\n``.
_DESTINATION = re.compile(
    rf"\]\({_PAST_BREAK}(?:<([^<>\n]+)>|([^)\s]+))"
    rf"|^{_DEFINITION_LABEL}[ \t]*"
    r"(?:\n[ \t>]*(?=(?:<[^<>\n]+>|(?:(?!<!--)\S)++)[ \t]*(?:$|[\"'(]|<!--)))?(?:<([^<>\n]+)>|(\S+))"
    r"|\b(?:href|src)[ \t]*=[ \t]*(?:\"([^\"\n]*)\"|'([^'\n]*)'|([^\s\"'<>=`]+))",
    re.MULTILINE | re.IGNORECASE,
)


def retarget_links(text: str, retarget: Callable[[str], str | None]) -> Retargeted:
    """*text* with each link destination the site shows replaced by what *retarget* gives for it.

    :func:`site_links` places each link the site shows at the span of *text* its address is written in, so a
    destination is rewritten there and nowhere else: a link in code, math, a comment or raw HTML keeps its bytes, as
    does everything else on the page. *retarget* takes a destination as written, fragment included, and gives the one
    to write in its place, or None to leave it; it is also asked about each destination the graph's readers count,
    each one read loosely, raw HTML's among them, and each one as the site could read it, so it must take any text.
    An empty destination, which names the page itself, stays as it is.

    The rewritten page is read again, and a place keeps its new destination only if the site then shows the same
    links, each under the same heading, with that place's address changed; a place it shows otherwise goes back, with
    each place it no longer finds beside it, and the page is read again. Until the graph reads links as the site does
    (0.9.0), :func:`markdown_links` and the loader must also find each link they count that names an old destination
    naming its new one, and nothing else changed; where they read a line otherwise, the place of each link on it goes
    back. So a place whose new destination would change what the page shows or what the graph reads keeps its old one
    and is stale, as is a place where the graph's readers end the destination elsewhere than the site, as they do one
    holding a '(' it balances, and a link they count where the site shows none.
    """

    read = _counted_links(text)
    page = published_lines(text)
    loose = [(match, match.group(match.lastindex)) for match in _DESTINATION.finditer(page)]
    asked = {target for _, _, target in read} | {destination for _, destination in loose}
    changed = {target: new for target in sorted(asked) if target and (new := retarget(target)) not in (None, target)}
    # And each destination the site could read: each loose one, and on the page as the site could read it, wherever
    # one can start and each value an attribute list can give a link's address; and each of those as the site could
    # read it otherwise.
    readings = {destination for _, destination in loose}
    for spelled in _spellings(text):
        values = {value for found in _ATTRIBUTE_VALUE.findall(spelled) for value in found if value}
        readings |= _readings(spelled) | values
    readings |= {cut for reading in readings for cut in _cut_readings(reading)}
    if not changed and all(retarget(reading) in (None, reading) for reading in sorted(readings - asked)):
        return Retargeted(text, (), (), ())
    try:
        shown = site_links(text)
    except SiteReadingError:
        # A page the site's converter cannot read shows no link, so none is placed.
        shown = []
    # An address the page spells otherwise, as an escape does, is asked about as the site reads it too.
    for link in shown:
        if link.href and link.href not in changed and (new := retarget(link.href)) not in (None, link.href):
            changed[link.href] = new
    # The destination the graph's line reader reads at each link's '[', by line and column.
    graph_reads = {(line, column): target for line, column, target, _ in markdown_links(text)}
    places: dict[int, tuple[int, str, str]] = {}
    # Each link the site shows naming an old destination: where its destination is written, as written, and whether
    # the graph's readers read another destination there.
    named: list[tuple[SiteLink, int | None, str, bool]] = []
    for link in shown:
        if link.href not in changed:
            continue
        start, written = _written(text, link)
        # As one written bare and holding '(' is: the graph's readers end it at its first ')', the site at the ')'
        # that balances the '('.
        parted = start is not None and graph_reads.get((link.line, link.column), written) not in (written, link.href)
        named.append((link, start, written, parted))
        if start is not None and not parted and (new := retarget(written)) not in (None, written):
            places[start] = (start, written, new)
    # The lines of the links each place gives its address to, where the graph's readers count them.
    users: dict[int, set[int]] = {}
    for link, start, _, _ in named:
        if start is not None and link.line is not None:
            users.setdefault(start, set()).add(link.line)
    # Rewrite every place and read the page again; a place the site or the graph's readers read otherwise goes back,
    # and the page is read again, until a reading holds or no place is left.
    written_at = [_written(text, link)[0] for link in shown]
    for _ in range(4):
        moved = _replaced(text, list(places.values()))
        wrong = _misplaced(shown, written_at, places, moved)
        if wrong is None:
            counted, troubled = _graph_stale(read, _counted_links(moved), changed)
            if not troubled:
                break
            wrong = {start for start in places if users.get(start, set()) & troubled}
        for start in wrong or list(places):
            del places[start]
    else:
        places, moved = {}, text
        counted, _ = _graph_stale(read, read, changed)
    stale, uncounted = _left(text, page, read, loose, named, places, counted, changed)
    return Retargeted(moved, tuple(sorted(stale)), tuple(sorted(uncounted)), ())


def _misplaced(
    shown: list[SiteLink], at: list[int | None], places: dict[int, tuple[int, str, str]], moved: str
) -> set[int] | None:
    """None if the site shows on *moved* each of *shown*, whose destinations are written at *at*, with the address of
    each link written at one of *places*, ``start: (start, old, new)``, changed to its new one, and nothing else;
    otherwise the places whose new address it shows nowhere, or none where what changed is no place's link."""

    if not places:
        return None
    try:
        after = site_links(moved)
    except SiteReadingError:
        return set()
    expected = [
        (places[start][2] if start in places else link.href, link.title, link.kind, link.section, link.line)
        for link, start in zip(shown, at, strict=True)
    ]
    if [(link.href, link.title, link.kind, link.section, link.line) for link in after] == expected:
        return None
    # Where each place's new destination starts once the places before it are rewritten.
    shift, at = 0, {}
    for start, old, new in sorted(places.values()):
        at[start] = start + shift
        shift += len(new) - len(old)
    found = {(link.span[0], link.href) for link in after if link.span is not None}
    return {start for start, (_, _, new) in places.items() if (at[start], new) not in found}


#: A destination as written from where it starts: up to its '>' in angle brackets, else up to a blank or a ')' that
#: closes no '(' it holds, a backslash escaping the character after it.
_WRITTEN_BARE = re.compile(r"(?:[^\s()\\]|\\.|\((?:[^\s()\\]|\\.)*\))+")


def _written(text: str, link: SiteLink) -> tuple[int | None, str]:
    """Where *link*'s destination is written in *text*, and the text written there: its span, where that is its
    address, or else the destination starting where the site read it, which spells the address otherwise, as an
    escape does; None where the site placed it nowhere."""

    if link.span is not None:
        return link.span[0], link.href
    if link.written is None or link.kind == "autolink":
        return None, link.href
    written = _written_at(text, link.written)
    return (link.written, written) if written is not None else (None, link.href)


def _written_at(text: str, at: int) -> str | None:
    """The destination written in *text* from *at*: up to its '>' in angle brackets, else as :data:`_WRITTEN_BARE`
    reads one; None where none is."""

    if at and text[at - 1] == "<":
        end = text.find(">", at)
        return text[at:end] if end > at and "\n" not in text[at:end] else None
    found = _WRITTEN_BARE.match(text, at)
    return found[0] if found else None


#: A backslash escape, as the site reads one in an inline link's destination: the character it escapes.
_ESCAPED = re.compile(r"\\(.)", re.DOTALL)
#: A destination up to a quote, which the site may read as opening a title, as in ``[a](b.md'title')``, and one up
#: to the first quote of the other kind after it, which it reads so where the first opens none, as in
#: ``[a](Euler's lemma.md "Euler")``.
_UNQUOTED = re.compile(r"[^'\"]*")
_UNQUOTED_OTHER = re.compile(r"[^'\"]*(?:'[^\"]*|\"[^']*)?")
#: The characters a backslash escapes in Markdown.
_PUNCTUATION = frozenset("!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~")
#: Where a destination the site reads can start, in a text whose line breaks are each a ``\n``: past an inline
#: link's ``](`` or a definition's ``]:`` and the blanks after it, and in its group a '<' and the blanks after that.
_OPENED = re.compile(rf"\](?:\(|:){_PAST_BREAK}(<{_PAST_BREAK})?")
#: A destination in angle brackets, up to the '>' that closes them, across a line break.
_ANGLED = re.compile(r"[^<>]*")
#: A definition's destination as the site reads it where no title is glued to it: up to a blank, past a ')' no
#: '(' opens.
_UP_TO_BLANK = re.compile(r"\S*")
#: A value an attribute list gives a link's address, read unquoted, as it reads one up to a blank, a tab among them
#: since the site expands tabs first, an '=' or the '}' that ends the list: once taking each escape whole, as the
#: site reads escapes before the list, and once not; and in quotes, up to the next quote of its kind on its line.
#: Each is read past the 'href=' alone, so that no value read at an earlier 'href=', which can run on into a later
#: one or to its opening quote, hides it.
_ATTRIBUTE_VALUE = re.compile(r"\bhref=(?=((?:\\.|[^ \t=}\n\\])*))(?=(?:\"([^\"\n]*)\"|'([^'\n]*)')?)(?=([^ \t=}\n]*))")
#: A destination up to its first '}' that no backslash escapes.
_BEFORE_BRACE = re.compile(r"(?:\\.|[^\\}])*", re.DOTALL)


def _spellings(text: str) -> set[str]:
    """*text* as the site could read it, each line break a ``\\n`` and without a byte-order mark, which the site
    strips first: as :func:`published_page` publishes it where it holds a '<!--' and a '-->', and else as written;
    and that as the site's converter reads it, without the characters Python-Markdown's preprocessor deletes, and
    with each tab expanded to the blanks up to the next stop, as that preprocessor expands it before anything else
    reads the page."""

    # The site drops a comment outside code before it reads a destination the comment touches, as in x.md<!-- c -->,
    # and keeps one that never closes. A page holding no tab and no character the preprocessor deletes is read once.
    scanned = published_page(text) if "<!--" in text and "-->" in text else _scanned(text.removeprefix("\ufeff"))
    return {scanned, scanned.replace("\x02", "").replace("\x03", "").expandtabs(_CODE_INDENT)}


def _readings(scanned: str) -> set[str]:
    """Each destination the site could read on *scanned*, a page whose line breaks are each a ``\\n``, wherever
    :data:`_OPENED` finds one can start: as :data:`_WRITTEN_BARE` reads it there, or up to the ')' that closes it,
    blanks and nested parentheses included, or, in angle brackets, up to the '>' that closes them, and a definition's
    as :data:`_UP_TO_BLANK` reads it and up to the last '(' and the last quote of each kind in that, where the site
    starts a title glued to it that holds a blank, as in ``[r]: 1)%20Intro.md(Chapter one)``; each without the
    blanks around it, with its escapes read, and up to a quote, to the first quote of the other kind after it, or to
    a blank, any of which can open a title; and each without the '<' before it and the '>' after it, which the site
    strips from a definition's. The loose reading misses some, as one holding a '(' the site balances or a blank, one
    in angle brackets across a line break, or a definition's that a byte-order mark, a comment or a character the
    site deletes hides from it."""

    readings: set[str] = set()
    for found in _OPENED.finditer(scanned):
        at, bare = found.end(), _WRITTEN_BARE.match(scanned, found.end())
        taken = {bare[0] if bare else "", _ANGLED.match(scanned, at)[0] if found[1] else _balanced(scanned, at)}
        if found[0][1] == ":":
            up_to_blank = _UP_TO_BLANK.match(scanned, at)[0]
            taken |= {up_to_blank, *(up_to_blank.rpartition(mark)[0] for mark in "(\"'")}
        for reading in taken:
            for spelled in (reading, _ESCAPED.sub(r"\1", reading)):
                readings |= {spelled.strip(), *spelled.split()[:1]}
                readings |= {_UNQUOTED.match(spelled)[0].strip(), _UNQUOTED_OTHER.match(spelled)[0].strip()}
    readings |= {reading.lstrip("<").rstrip(">") for reading in readings}
    readings.discard("")
    return readings


def _cut_readings(destination: str) -> set[str]:
    """What the site could read of *destination* otherwise: without the characters Python-Markdown's preprocessor
    deletes and the '<' before it and the '>' after it, as the site strips a definition's angle brackets; with each
    code span in it read as its text without the blanks around it, which the site writes into an address in its place;
    and up to its first '}' no backslash escapes, where an attribute list's value ends, as the site reads escapes
    first, or up to each '<' in it, where raw HTML it is written in or a comment can end it; and each of those with
    its escapes read, as an escaped '#' is a fragment's to the site."""

    text = destination.replace("\x02", "").replace("\x03", "").lstrip("<")
    ends = [index for index, character in enumerate(text) if character == "<"] + [_BEFORE_BRACE.match(text).end()]
    cuts = {text, _CODE_SPAN.sub(lambda span: span[2].strip() if span[1] else span[0], text)}
    cuts |= {text[:end] for end in ends}
    cuts |= {_ESCAPED.sub(r"\1", cut) for cut in cuts}
    return {cut.rstrip(">") for cut in cuts} - {""}


def _balanced(text: str, at: int) -> str:
    """*text* from *at* up to the ')' that closes no '(' after it, past escapes, or up to the end of its line."""

    depth, index = 0, at
    while index < len(text) and text[index] not in "\r\n":
        character = text[index]
        if character == "\\" and index + 1 < len(text) and text[index + 1] not in "\r\n":
            index += 2
            continue
        if character == "(":
            depth += 1
        elif character == ")":
            if not depth:
                break
            depth -= 1
        index += 1
    return text[at:index]


def _graph_stale(
    read: Counter[tuple[int, int, str]], after: Counter[tuple[int, int, str]], changed: Mapping[str, str]
) -> tuple[Counter[tuple[int, int, str]], set[int]]:
    """What the graph's readers find on a page rewritten, *after*, against what they found before, *read*: how many of
    the links each reading counts on a line name an old destination of *changed* and still name it, by reading, line
    and that destination; and the lines where the rewritten page reads otherwise than each link moving would, a link
    changing, appearing or going that no move explains. A reading's links on a line are matched, as :func:`_kept`
    matches them, to what it finds there now. Links that swap destinations, each one's new destination another's old
    one, read as moved even where they are left as they were, as the counts cannot tell the two apart; a move never
    swaps two destinations."""

    found: dict[tuple[int, int], tuple[list[str], Counter[str]]] = {}
    for (reading, line, target), count in read.items():
        found.setdefault((reading, line), ([], Counter()))[0].extend([target] * count)
    for (reading, line, target), count in after.items():
        found.setdefault((reading, line), ([], Counter()))[1][target] += count
    stale: Counter[tuple[int, int, str]] = Counter()
    troubled: set[int] = set()
    for (reading, line), (before, now) in found.items():
        if Counter(changed.get(target, target) for target in before) == now:
            continue
        kept, otherwise = _kept(sorted(before), now, changed)
        stale.update((reading, line, old) for old in kept)
        if otherwise:
            troubled.add(line)
    return stale, troubled


def _kept(before: list[str], now: Counter[str], changed: Mapping[str, str]) -> tuple[list[str], bool]:
    """Which of *before*, the destinations a reading found on a line, it still finds as they were among *now*, what it
    finds there on the page rewritten; and whether anything is left over on either side. Each is matched to its new
    destination or to itself, as many as can be, and to itself where either would do: two spellings of one file, or
    one link's new destination that is another's old one, still pair off. The links to one destination are matched
    together, so a line holding many costs little."""

    olds = Counter(before)
    # Where each old destination can go, itself first, of what the rewritten page finds; and which go to each found.
    goes = {old: [target for target in dict.fromkeys((old, changed.get(old, old))) if now[target]] for old in olds}
    takers = {target: [old for old in olds if target in goes[old]] for target in now}
    flow: Counter[tuple[str, str]] = Counter()
    left, room = Counter(olds), Counter(now)
    for old in olds:
        if old in goes[old]:
            flow[old, old] = taken = min(left[old], room[old])
            left[old], room[old] = left[old] - taken, room[old] - taken
    while True:
        # A shortest path from an old destination with links left to a found one with room: an old destination steps to
        # where it can go, and a found one with no room back to an old destination some of whose links it holds.
        came: dict[tuple[bool, str], tuple[bool, str] | None] = {(True, old): None for old in olds if left[old]}
        queue, end = deque(came), None
        while queue and end is None:
            node = queue.popleft()
            is_old, value = node
            steps = (
                [(False, target) for target in goes[value]]
                if is_old
                else [(True, old) for old in takers[value] if flow[old, value]]
            )
            for step in steps:
                if step not in came:
                    came[step] = node
                    if not step[0] and room[step[1]]:
                        end = step
                        break
                    queue.append(step)
        if end is None:
            break
        path = [end]
        while (back := came[path[-1]]) is not None:
            path.append(back)
        path.reverse()
        moves = list(itertools.pairwise(path))
        amount = min([left[path[0][1]], room[end[1]]] + [flow[old, target] for (_, target), (_, old) in moves[1::2]])
        for (is_old, one), (_, other) in moves:
            if is_old:
                flow[one, other] += amount
            else:
                flow[other, one] -= amount
        left[path[0][1]] -= amount
        room[end[1]] -= amount
    kept = [old for old in sorted(olds) if old in changed for _ in range(flow[old, old])]
    return kept, sum(flow.values()) < max(len(before), now.total())


def _left(
    text: str,
    page: str,
    read: Counter[tuple[int, int, str]],
    loose: list[tuple[re.Match[str], str]],
    named: list[tuple[SiteLink, int | None, str, bool]],
    places: Mapping[int, tuple[int, str, str]],
    counted: Counter[tuple[int, int, str]],
    changed: Mapping[str, str],
) -> tuple[set[tuple[int, str]], set[tuple[int, str]]]:
    """``(line, destination)`` for each link :func:`retarget_links` leaves naming an old destination of *changed*,
    with *places* rewritten, and for each such destination no reader counts.

    The graph's readers, which found *read* on *text*, still count the links *counted* holds, by reading, line and old
    destination, and are asked where each reads it: the page is read again with each place that holds an old
    destination, a site place of *named* or one the loose reading of *page* finds, holding a name no page holds as
    :func:`_probed` writes it over its last word; then, where a reading is told the places of fewer of those links on
    a line than *counted* holds, as of one it reads only part of, over each place's first word. A reading tells where
    it reads a destination only where it finds it there as often as on *text*, each word put back, so a name that adds
    or drops a reading there tells nothing. Such a link is named on the line of each place they read its old
    destination from, and on its own where a reading is still told the places of fewer of those links than *counted*
    holds. A link the site shows that kept its old destination is named on its place's line, unless the readers named
    it there; one it shows at no place, where its address is written after a ``](`` or ``]:``, at no other place and
    at none where a mark the site always reads would have placed it, as one written bare in code on the line of its
    ``](`` would have, or else on its own line or the first; and a place nothing reads is uncounted.
    Where they count none, they read none.
    """

    starts, breaks = _line_starts(text), _line_starts(page)
    # Each place that holds an old destination, by where it starts in *text*: the destination as read there.
    left: dict[int, str] = {}
    for match, destination in loose:
        line, column = _spot(breaks, match.start(match.lastindex))
        if destination in changed:
            left.setdefault(starts[line - 1] + column, destination)
    for _, start, written, _ in named:
        if start is not None:
            left.setdefault(start, written)
    for start in places:
        left.pop(start, None)
    name = "autoformplace"
    while name in text:
        name += "x"
    tagged = re.compile(re.escape(name) + r"\d+")
    reads: dict[int, set[int]] = {}
    # The places the readers read each destination from, by line, with the word put back: what they read from each
    # on the page as written.
    read_from: dict[tuple[int, str], set[int]] = {}
    # Where the readers count no old destination, they read none of these places. Each holds a name and an index as
    # _probed writes them, but one it can give none and one that overlaps the place before it, which stay as written.
    # The readings, by reading, line and destination, that name a link left with its old destination and are not yet
    # told where they read it from:
    missing = set(counted) if left else set()
    order, opened = sorted(left), _opened(text) if missing else []
    for first in (False, True):
        if not missing:
            break
        probes: list[tuple[int, str, str]] = []
        words: dict[str, tuple[int, str]] = {}
        for index, at in enumerate(order):
            if probes and at < probes[-1][0] + len(probes[-1][1]):
                continue
            tag, number = f"{name}{index}", _spot(starts, at)[0]
            # The lines the place is written on, and where each place written inside it is in it.
            last, end = _spot(starts, at + max(len(left[at]) - 1, 0))[0], at + len(left[at])
            rows, spot = text[starts[number - 1] : starts[last]], at - starts[number - 1]
            nested = order[index + 1 : bisect.bisect_left(order, end)]
            inner = [(other - at, other - at + len(left[other])) for other in nested]
            probed = _probed(rows, spot, left[at], tag, first=first, inner=inner, opened=opened[number - 1 : last])
            if probed is not None:
                probes.append((at, left[at], probed[0]))
                words[tag] = (at, probed[1])
        # What the readers find on the page so read, each word put back, and where each reading named a place.
        back: Counter[tuple[int, int, str]] = Counter()
        tags: list[tuple[tuple[int, int, str], int, int]] = []
        for (reading, line, target), count in _counted_links(_replaced(text, probes)).items():
            # A destination the readers read over two places holds both names: it is read from the first.
            if found := [name for name in tagged.findall(target) if name in words]:
                target = tagged.sub(lambda name: words[name[0]][1] if name[0] in words else name[0], target)
                tags.append(((reading, line, target), words[found[0]][0], count))
            back[reading, line, target] += count
        told: Counter[tuple[int, int, str]] = Counter()
        for key, at, count in tags:
            if back[key] == read[key] and (not first or key in missing):
                reads.setdefault(at, set()).add(key[1])
                read_from.setdefault((key[1], key[2]), set()).add(at)
                told[key] += count
        missing = {key for key in missing if told[key] < counted[key]}
    stale: set[tuple[int, str]] = set()
    named_at: set[int] = set()
    untold = {(line, target) for _, line, target in missing}
    left_naming = {(line, old) for _, line, old in counted}
    for line, old in left_naming:
        sources = read_from.get((line, old), set())
        stale |= {(_spot(starts, place)[0], old) for place in sources}
        if (line, old) in untold or not sources:
            stale.add((line, old))
        named_at |= sources
    olds = {old for _, old in left_naming}
    # What each place rewritten or named holds, where an address the site shows at no place is not written.
    taken = [(begin, was) for begin, was, _ in places.values()] + [(place, left[place]) for place in named_at]
    taken += [(start, written) for _, start, written, _ in named if start is not None]
    scanned, marked = _scanned(text), None
    for link, start, _, _ in named:
        if start in places or start in named_at:
            continue
        if start is not None:
            stale.add((_spot(starts, start)[0], link.href))
            continue
        # The site shows it at no place: where its address, maybe with escapes, is written as a destination, but not
        # where a mark the site always reads stands, which a link's address there would have carried: one written bare
        # on the line of its '](' or ']:'.
        if marked is None:
            marked = _link_candidates(text, risky=False)[0]
        spelled = re.compile(
            "".join(f"\\\\?{re.escape(c)}" if c in _PUNCTUATION else re.escape(c) for c in link.href)
            + r"(?![^\s)>\"'])"
        )
        written = {
            _spot(starts, found.end())[0]
            for found in _OPENED.finditer(scanned)
            if spelled.match(scanned, found.end())
            and found.end() not in marked
            and not any(begin <= found.end() < begin + len(was) for begin, was in taken)
        }
        if written:
            stale |= {(line, link.href) for line in written}
        elif link.line is not None:
            stale.add((link.line, link.href))
        elif link.href not in olds:
            stale.add((1, link.href))
    shown = {start for _, start, _, _ in named if start is not None}
    uncounted: set[tuple[int, str]] = set()
    for match, destination in loose:
        line, column = _spot(breaks, match.start(match.lastindex))
        at = starts[line - 1] + column
        if destination in changed and at not in shown and not reads.get(at) and (line, destination) not in stale:
            uncounted.add((line, destination))
    return stale, uncounted


def _probed(
    line: str,
    at: int,
    place: str,
    tag: str,
    *,
    first: bool,
    inner: list[tuple[int, int]],
    opened: list[tuple[bool, ...]],
) -> tuple[str, str] | None:
    """*place*, which starts at *at* in *line*, the lines it is written on, with *tag* in place of its last word, or
    *first* word, outside square brackets, comments and each place written inside it, at a ``(start, end)`` of
    *inner* in *place*, so a label, a comment and another place stay, and that word; or, where no such word will do,
    with *tag* at its end, before any comments it ends with and inside the angle brackets it is written in, and an
    empty word. A word is a run of letters and digits. A word or the end will do only where the readers still take
    each of those lines as they did, as :func:`_shape` reads it with each comment *opened* says a reader has open
    where it starts, and the end only where it touches no place of *inner*; where neither will, as on a line
    ``<math>``, None, and the place is not asked about."""

    def hidden(found: re.Match[str]) -> str:
        return "_" * len(found[0])

    def shapes(rows: list[str]) -> list[tuple[tuple[object, ...], ...]]:
        return [tuple(_shape(row, inside) for inside in states) for row, states in zip(rows, opened, strict=True)]

    def keeps(probed: str) -> bool:
        return shapes((line[:at] + probed + line[at + len(place) :]).splitlines()) == shape

    shape = shapes(line.splitlines())
    seen = _BRACKETED.sub(hidden, _PLACE_COMMENT.sub(hidden, place))
    for begin, stop in inner:
        seen = seen[:begin] + "_" * len(seen[begin:stop]) + seen[stop:]
    words = list(_WORD.finditer(seen))
    for word in words if first else reversed(words):
        if keeps(probed := place[: word.start()] + tag + place[word.end() :]):
            return probed, word[0]
    end = len(place) - 1 if len(place) > 1 and place[0] == "<" and place[-1] == ">" else len(place)
    for found in reversed(list(_PLACE_COMMENT.finditer(place, 0, end))):
        if found.end() < end:
            break
        end = found.start()
    if any(begin <= end <= stop for begin, stop in inner):
        return None
    return (probed, "") if keeps(probed := place[:end] + tag + place[end:]) else None


def _shape(line: str, inside: bool) -> tuple[object, ...]:
    """What the graph's readers take *line*, a line without its line break, for where they split a page into blocks
    and mask its code, with its comments cut out as they cut them, *inside* one that an earlier line opened or not:
    how many quote markers open it, whether anything follows them, and whether it starts raw HTML, a heading, a
    thematic break, a setext underline, a table's separator row, a list item, display math, or a fence, with which
    marker, and one that can close a fence."""

    line = strip_line_comments(line, inside)[0]
    content, markers = _unquoted(line)
    fence = FENCE.match(content)
    return (
        markers,
        not content.strip(),
        _raw_html(line),
        content.startswith("#"),
        bool(HEADING.match(content)),
        bool(_BREAK.match(content.expandtabs(_CODE_INDENT))),
        bool(_SETEXT.match(content)),
        bool(_TABLE_SEPARATOR.match(content)),
        bool(_LIST_ITEM.match(line) or _LIST_ITEM.match(content)),
        bool(_ITEM_MARKER.match(content)),
        content.lstrip().startswith(_DISPLAY_MATH),
        fence[1] if fence else None,
        bool(FENCE_CLOSE.match(content)),
    )


#: A run of letters and digits.
_WORD = re.compile(r"[^\W_]+")
#: A part of a destination in square brackets, as a label is, holding none.
_BRACKETED = re.compile(r"\[[^\[\]]*\]")
#: An HTML comment in a destination as written, up to its '-->' or to the end.
_PLACE_COMMENT = re.compile(r"<!--(?:.*?-->|.*)", re.DOTALL)
#: The line breaks :meth:`str.splitlines` reads besides ``\n`` and ``\r\n``, each written as a ``\n``.
_OTHER_BREAKS = dict.fromkeys(map(ord, "\r\v\f\x1c\x1d\x1e\x85\u2028\u2029"), "\n")


def _opened(text: str) -> list[tuple[bool, ...]]:
    """Whether each line of *text* starts inside a comment an earlier line opened, as each of the graph's readers that
    reads the line cuts comments, once for each answer they give: :func:`markdown_links`, as :func:`content_lines`
    masks the page, and the loader, as :func:`mask_code_and_comments` masks what follows the frontmatter."""

    lines = text.splitlines()
    body = frontmatter_end(lines)
    whole: set[int] = set()
    after: set[int] = set()
    _mask_fences_and_comments(lines, set(), continued=whole)
    _mask_fences_and_comments(lines[body:], set(), unclosed_fence_is_text=True, continued=after)
    opened: list[tuple[bool, ...]] = []
    for index in range(len(lines)):
        inside = {index in whole}
        if index >= body:
            inside.add(index - body in after)
        opened.append(tuple(sorted(inside)))
    return opened


def _scanned(text: str) -> str:
    """*text* with each line break written as a ``\\n``, as :func:`published_lines` writes it, every offset kept."""

    return text.replace("\r\n", " \n").translate(_OTHER_BREAKS)


def _replaced(text: str, places: list[tuple[int, str, str]]) -> str:
    """*text* with each of *places*, ``(start, old, new)``, written with its new destination."""

    pieces: list[str] = []
    end = 0
    for start, old, new in sorted(places):
        pieces += [text[end:start], new]
        end = start + len(old)
    return "".join(pieces) + text[end:]


def _line_starts(text: str) -> list[int]:
    """Where each line of *text* starts, as :meth:`str.splitlines` breaks it, and where the text ends."""

    starts = [0]
    for line in text.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    return starts


def _spot(starts: list[int], offset: int) -> tuple[int, int]:
    """The line number and column of *offset* in a text whose lines start at *starts*."""

    line = bisect.bisect_right(starts, offset)
    return line, offset - starts[line - 1]


def _counted_links(text: str) -> Counter[tuple[int, int, str]]:
    """``(reading, line number, target)`` for each link in *text* that :func:`markdown_links` or the loader reads.

    Each reads a line alone, as :func:`_line_links` does, and a block at a
    time, readings 0 and 1 for :func:`markdown_links`, which reads the whole
    text, masked as :func:`content_lines` masks it, and 2 and 3 for the
    loader, which reads what follows the frontmatter, masked as
    :func:`mask_code_and_comments` masks it.
    """

    lines = text.splitlines()
    body = frontmatter_end(lines)
    found: Counter[tuple[int, int, str]] = Counter()
    for reading, offset, masked in ((0, 0, content_lines(text)), (2, body, mask_code_and_comments(lines[body:]))):
        references, line_references = link_definitions(masked), link_definitions(masked, alone=True)
        for start, stop in text_blocks(masked):
            for index, _, target in _line_links(masked[start:stop], line_references):
                found[(reading, offset + start + index + 1, target)] += 1
            for index, _, target in _block_links(masked[start:stop], references):
                found[(reading + 1, offset + start + index + 1, target)] += 1
    return found


@dataclass(frozen=True, slots=True)
class PublishedTable:
    """A table as the site publishes it, in the text a reader sees."""

    headers: tuple[str, ...]
    rows: tuple[tuple[str, ...], ...]


@lru_cache(maxsize=1)
def _converter() -> pymarkdown.Markdown:
    """One converter, reused. Heading IDs are scoped per run, so this is safe."""

    return site_converter()


def render_html(text: str) -> str:
    """Render ``text`` exactly as the generated site would."""

    converter = _converter()
    converter.reset()
    try:
        return converter.convert(text)
    except Exception:
        # A conversion that fails midway leaves the converter unable to render
        # the next document, and ``reset`` does not repair it.
        _converter.cache_clear()
        raise


def render_tree(text: str, *, allow_html: bool = True) -> object | None:
    """Render ``text`` and parse the result the way a browser would.

    HTML5 tree construction is the point, not tokenising. Browsers repair
    malformed markup rather than reject it, and the repair is what decides what a
    reader ends up seeing: ``<span hidden />`` opens an element that stays open,
    because self-closing syntax does not apply to non-void elements, while a
    second ``<p>`` implicitly closes the first. A tokeniser sees neither, so it
    gets both the hiding and the showing wrong.
    """

    try:
        rendered = render_html(text)
        # The converter also stashes character references. Validate their
        # original spelling, never entity-decode a raw tag into trusted markup.
        # HTML5 parses these as text; generated math and escaped code are not
        # raw HTML. Unknown names and every other stashed fragment stay rejected.
        if not allow_html and any(
            not (
                isinstance(block, str) and re.fullmatch(ENTITY_RE, block)
                and (block.startswith("&#") or block[1:] in html.entities.html5)
            )
            for block in _converter().htmlStash.rawHtmlBlocks
        ):
            return None
    except Exception:
        return None
    try:
        return html5lib.parse(rendered, treebuilder="etree", namespaceHTMLElements=False)
    except Exception:
        return None


#: What could be markup where render writes a title itself, as references.
_TITLE_REFERENCES = str.maketrans({character: f"&#{ord(character)};" for character in "&<>\"'`*_[]$\\"})


@lru_cache(maxsize=4096)
def title_text(title: str) -> str:
    """``title``, Markdown an author wrote, as the plain text a reader sees,
    with every character that could be markup written as a numeric reference.

    Render writes titles into headings, navigation entries, and page metadata,
    and the theme prints the last two as they are. A reference reads as its
    character in all three, so a title only ever reads as text."""

    return name_text(rendered_visible_text(title))


def name_text(name: str) -> str:
    """``name``, such as a file's, with :func:`title_text`'s references and
    nothing read as Markdown first, so a name that holds a tag shows it."""

    return name.translate(_TITLE_REFERENCES)


def rendered_visible_text(value: str, *, formula: Callable[[str], str] | None = None) -> str:
    """Return the text a reader sees once ``value`` is published.

    Deciding whether a fragment of Markdown *says* anything means looking at what
    it renders to, not at its source: a URL is not prose, a tag is not evidence,
    and text a browser hides is not either. With ``formula``, each formula reads
    as ``formula`` gives its TeX, delimiters included, rather than as typed.
    """

    tree = render_tree(value)
    if tree is None:
        # Content the renderer cannot process shows the reader nothing we can
        # vouch for, so report no visible text rather than guess.
        return ""
    return _collapse("".join(_visible_parts(tree, hidden=False, formula=formula)))


def page_title(text: str, *, formula: Callable[[str], str] | None = None) -> str | None:
    """The title MkDocs takes from the page ``text``, as the text a reader
    sees: its first block's, when that block is an H1, else None, and MkDocs
    titles the page by its file's name. ``formula`` is as for
    :func:`rendered_visible_text`."""

    tree = render_tree(text)
    body = tree.find("body") if tree is not None else None
    first = body[0] if body is not None and len(body) else None
    if first is None or first.tag != "h1":
        return None
    return _collapse("".join(_visible_parts(first, hidden=False, formula=formula))) or None


def yaml_string(value: str) -> str:
    """``value`` as a YAML double-quoted string MkDocs reads back as written:
    JSON's escapes, with a character above U+FFFF as YAML's ``\\U`` escape,
    since YAML refuses the surrogate pair JSON writes for it."""

    return re.sub(
        r"\\u(d[89ab][0-9a-f]{2})\\u(d[c-f][0-9a-f]{2})",
        lambda pair: "\\U%08X" % (0x10000 + ((int(pair[1], 16) - 0xD800) << 10) + (int(pair[2], 16) - 0xDC00)),
        json.dumps(value),
    )


def header_title(title: str) -> str:
    """The ``title:`` line of a page's header for ``title``, the text a reader
    sees: the theme prints a page's metadata as it is, so ``&``, ``<``, ``>``
    and ``"`` are written as references, in a YAML string."""

    return "title: " + yaml_string(html.escape(title, quote=False).replace('"', "&quot;"))


def visible_prose(value: str) -> str:
    """Return the prose a reader sees once ``value`` is published.

    Headings, code blocks and diagrams are left out: a heading names what
    follows and a block of code illustrates it, but neither says it. Inline
    code stays, because a sentence may name a declaration.
    """

    tree = render_tree(value)
    if tree is None:
        return ""
    for element in tree.iter():
        if _local_name(element) in _NON_PROSE_TAGS or "mermaid" in element.get("class", "").split():
            element.set("hidden", "")
    return _collapse("".join(_visible_parts(tree, hidden=False)))


#: What may stand between the links of a list that says nothing besides them:
#: spaces, commas, semicolons, periods and "and".
_LINK_LIST_JOINERS = re.compile(r"(?:[\s,;.]|\band\b)*", re.IGNORECASE)


def only_links(value: str, links: int) -> bool:
    """Whether a reader sees nothing in ``value`` but ``links`` links, joined
    by commas, semicolons, periods or "and": no image, no other link, and no
    other text or mark. False when the renderer cannot process it."""

    tree = render_tree(value)
    if tree is None:
        return False
    seen = 0
    for element in tree.iter():
        name = _local_name(element)
        if name == "img":
            return False
        if name == "a":
            seen += 1
            element.set("hidden", "")
    rest = _collapse("".join(_visible_parts(tree, hidden=False)))
    return seen == links and _LINK_LIST_JOINERS.fullmatch(rest) is not None


def has_substance(visible: str) -> bool:
    """Whether anything a reader could act on survives emphasis and punctuation."""

    return bool(re.search(r"\w", re.sub(r"[*_~\\]", "", visible)))


def is_placeholder(visible: str) -> bool:
    """Whether the text only announces that a decision is still outstanding.

    Two shapes are rejected. Text whose every word is a placeholder, however
    decorated -- ``TBD``, ``**TODO.**`` -- and text that opens with one used as
    a marker, where a colon, an em dash, ``--``, or a hyphen or en dash and a
    space separates it from the rest: ``TODO: choose a milestone``.

    A status word that merely begins a sentence is left alone, because it is
    usually carrying real information: "Pending Mathlib PR 1234" and "Unknown
    provenance, excluded by agreement" both name something a reader can check.
    Rejecting those pushed authors toward vaguer wording to satisfy the checker.

    The gap this leaves is a marker followed by other punctuation or none, as
    in "TODO. Choose a milestone" or "TODO choose a milestone". That reads as
    prose to any rule cheap enough to trust, so it is left to human review
    rather than guessed at.
    """

    stripped = re.sub(r"[*_~\\]", "", visible)
    words = re.findall(r"\w+", stripped.casefold())
    if not words:
        return False
    if all(word in _PLACEHOLDER_WORDS for word in words):
        return True
    if words[0] not in _PLACEHOLDER_WORDS:
        return False
    _, _, remainder = stripped.casefold().partition(words[0])
    return _MARKER_PUNCTUATION.match(remainder) is not None


def published_tables(text: str) -> list[PublishedTable]:
    """Return every table ``text`` publishes, in the text a reader sees.

    Whether a table renders at all depends on its surroundings, not only on its
    own two structural lines: a paragraph directly above the header makes the
    whole thing one lazy paragraph instead. Rows come back alongside the headers
    so a caller can tell *which* published table its source lines became, rather
    than trusting that a matching header somewhere on the page is the same table.

    Only tables a reader can actually see are returned. Hiding propagates down
    from ancestors, so a table inside ``<div hidden>`` counts no more than one
    carrying ``hidden`` itself, and a hidden row inside a visible table drops out
    while its siblings remain.
    """

    tree = render_tree(text)
    if tree is None:
        return []
    tables: list[PublishedTable] = []
    _collect_tables(tree, hidden=False, tables=tables)
    return tables


def _collect_tables(element: object, hidden: bool, tables: list[PublishedTable]) -> None:
    # An explicit stack, so markup nested a thousand elements deep cannot
    # exhaust the interpreter's own. Children go on in reverse, so tables come
    # off in document order.
    pending: list[tuple[object, bool]] = [(element, hidden)]
    while pending:
        item, inherited = pending.pop()
        if not isinstance(item.tag, str):
            continue
        concealed = _conceals(item, inherited)
        if _local_name(item) == "table" and not concealed:
            tables.append(_read_table(item))
        # Walk on regardless: a nested table inherits this one's visibility.
        pending.extend((child, concealed) for child in reversed(item))


def _read_table(element: object) -> PublishedTable:
    headers: tuple[str, ...] = ()
    rows: list[tuple[str, ...]] = []
    for row in _visible_rows(element, hidden=False):
        # A concealed cell is not an empty column, it is no column at all. Keeping
        # it as an empty string invents a phantom column, which both hides a
        # table whose visible headers match and invents mismatches in one whose
        # rows do.
        cells = [
            child
            for child in row
            if isinstance(child.tag, str) and not _conceals(child, hidden=False)
        ]
        heading_cells = tuple(_cell_text(cell) for cell in cells if _local_name(cell) == "th")
        body_cells = tuple(_cell_text(cell) for cell in cells if _local_name(cell) == "td")
        if heading_cells and not headers:
            headers = heading_cells
        elif body_cells:
            rows.append(body_cells)
    return PublishedTable(headers, tuple(rows))


def _visible_rows(element: object, hidden: bool) -> list[object]:
    """Return the rows of one table that a reader can see, skipping nested ones."""

    rows: list[object] = []
    # An explicit stack, as in _collect_tables: a caption can hold markup nested
    # a thousand elements deep.
    pending: list[tuple[object, bool]] = [(child, hidden) for child in reversed(element)]
    while pending:
        child, inherited = pending.pop()
        if not isinstance(child.tag, str):
            continue
        tag = _local_name(child)
        if tag == "table":
            # A nested table's rows belong to it, not to this one.
            continue
        concealed = _conceals(child, inherited)
        if tag == "tr":
            if not concealed:
                rows.append(child)
            continue
        pending.extend((grandchild, concealed) for grandchild in reversed(child))
    return rows


def _conceals(element: object, hidden: bool) -> bool:
    """Whether ``element`` and its contents are kept from the reader."""

    return hidden or _local_name(element) in _NON_VISIBLE_TAGS or "hidden" in element.attrib


def _local_name(element: object) -> str:
    return str(element.tag).rsplit("}", 1)[-1]


def _cell_text(cell: object) -> str:
    return _collapse("".join(_visible_parts(cell, hidden=False)))


def _collapse(text: str) -> str:
    """Collapse whitespace the way HTML does when it draws text."""

    return _WHITESPACE.sub(" ", text).strip()


def _visible_parts(element: object, hidden: bool, formula: Callable[[str], str] | None = None) -> list[str]:
    """Walk a parsed tree, collecting only the text a browser would draw, with
    each formula as ``formula`` reads its TeX when it is given."""

    parts: list[str] = []
    # An explicit stack, so markup nested a thousand elements deep cannot
    # exhaust the interpreter's own.
    pending: list[tuple[object, bool]] = [(element, hidden)]
    while pending:
        item, inherited = pending.pop()
        if isinstance(item, str):
            parts.append(item)
            continue
        if not isinstance(item.tag, str):
            # A comment or processing instruction. Its text is markup, not
            # content, and a reader never sees it. Any tail text belongs to the
            # parent, which queued it below.
            continue
        concealed = _conceals(item, inherited)
        if formula is not None and not concealed and FORMULA_CLASS in (item.get("class") or "").split():
            # Only a formula span is read this way: TeX delimiters in code or
            # escaped as text stay as the reader sees them.
            parts.append(formula("".join(item.itertext())))
            continue
        if not concealed and item.text:
            parts.append(item.text)
        for child in reversed(item):
            # Tail text sits in this element, not the child, so it is hidden
            # only when this element is.
            if not concealed and child.tail:
                pending.append((child.tail, False))
            pending.append((child, concealed))
    return parts


def frontmatter_end(lines: list[str]) -> int:
    """Return the index of the first line after any YAML frontmatter block."""

    if not lines or lines[0].strip() != "---":
        return 0
    for index in range(1, len(lines)):
        if lines[index].strip() == "---":
            return index + 1
    return len(lines)


@dataclass(frozen=True, slots=True)
class ArticleSection:
    """One H2 section of an article."""

    #: The heading's text with comments removed, as the graph loader reads it.
    title: str
    #: The heading line exactly as the author wrote it.
    heading: str
    #: The author's Markdown up to the next H2, without surrounding blank lines.
    body: str


@dataclass(frozen=True, slots=True)
class ArticleParts:
    """An article body split at its published H2 headings.

    ``statement`` is everything no H2 section holds: the text between the
    frontmatter and the first H2, and the text under an H1 title written below
    an H2, with the title line removed. It is the author's Markdown, untouched
    apart from surrounding blank lines, so a caller that publishes it publishes
    what was written and indentation keeps its meaning.
    """

    statement: str
    sections: tuple[ArticleSection, ...]


def article_parts(text: str) -> ArticleParts:
    """Split an article into its statement and its H2 sections.

    This is the one definition of where a statement ends, for the audit and
    for the published page alike. A heading counts only where
    :func:`mask_fences_and_comments` leaves it visible, so ``## Proof`` inside a
    fenced block or an HTML comment ends nothing; nor does one in an indented
    code block, too deep for ``HEADING``. A heading below level two belongs to
    whatever it sits in. A fence that never closes is read as text, unlike in
    :func:`content`, so a heading after it still counts. A comment that never
    closes hides every heading after it; the audit then reports the sections it
    cannot see.
    """

    lines = text.splitlines()
    body = lines[frontmatter_end(lines) :]
    # An indented code line needs no masking: four leading spaces already
    # keep it from matching HEADING.
    continued: set[int] = set()
    masked = _mask_fences_and_comments(body, set(), unclosed_fence_is_text=True, continued=continued)

    title = next((index for index, line in enumerate(masked) if _heading_level(line) == 1), None)
    breaks = [index for index, line in enumerate(masked) if index == title or _heading_level(line) == 2]

    # The statement is whatever no section holds: the text before the first
    # heading and the text under the title. A title written below a section
    # ends that section, so the statement beneath it is not lost into it.
    statement = body[: breaks[0]] if breaks else body
    sections: list[ArticleSection] = []
    for start, stop in zip(breaks, [*breaks[1:], len(body)]):
        if start == title:
            statement = [*statement, *_open_comment(body[start], start + 1 in continued), *body[start + 1 : stop]]
        else:
            sections.append(
                ArticleSection(
                    title=HEADING.match(masked[start]).group(2).strip(),
                    heading=body[start],
                    body=_trim(body[start + 1 : stop]),
                )
            )
    return ArticleParts(statement=_trim(statement), sections=tuple(sections))


def _open_comment(title_line: str, leaves_open: bool) -> list[str]:
    """Return the comment a title line leaves open, so the statement keeps it.

    The title line is dropped from the statement. A comment begun on it and
    closed further down would otherwise lose its opener, and the text it hides
    would read as prose. Whether it leaves one open is the masking's reading,
    which knows whether the line may continue a code span from the line above.
    """

    if not leaves_open:
        return []
    return [title_line[title_line.rfind("<!--") :]]


def _trim(lines: list[str]) -> str:
    """Join ``lines`` without the blank ones at either end."""

    start, end = 0, len(lines)
    while start < end and not lines[start].strip():
        start += 1
    while end > start and not lines[end - 1].strip():
        end -= 1
    return "\n".join(lines[start:end])


def _heading_level(line: str) -> int:
    heading = HEADING.match(line)
    return len(heading.group(1)) if heading else 0


def site_converter() -> pymarkdown.Markdown:
    """Return a converter configured exactly as the generated site is."""

    return pymarkdown.Markdown(
        extensions=list(SITE_EXTENSIONS),
        extension_configs=SITE_EXTENSION_CONFIGS,
    )


@dataclass(frozen=True, slots=True)
class SiteLink:
    """A link the site shows on a page, as :func:`site_links` reads it."""

    #: The address the page links.
    href: str
    #: The link's title, or None.
    title: str | None
    #: What wrote the destination the link takes its address from: ``"inline"``, ``"reference"`` (a definition)
    #: or ``"autolink"`` (``<https://...>`` or ``<name@host>``); None for a link no mark placed.
    kind: str | None
    #: The text of the H2 heading the site shows the link under (or in), or None before the first and after an H1.
    section: str | None
    #: The line of the page's text the page shows the link on: where its text starts, after the ``[``, for an inline
    #: or a reference link alike, or where its destination stands for an autolink or a reference link whose text is
    #: ``[]``; None for a link no mark placed.
    line: int | None
    #: Where on that line the link stands, in code points of the line as written: its ``[``, an autolink's ``<``, or
    #: the destination of a reference link whose text is ``[]``; None for a link no mark placed.
    column: int | None
    #: Where in the page's text the address stands, ``(start, end)``, when the text there is the address itself.
    span: tuple[int, int] | None
    #: Where in the page's text the destination the address was read from starts, though the text there may spell it
    #: otherwise, as an escape does; None for a link no mark placed, and for an autolink whose text is not its address.
    #: Left out of comparisons, so a link built without it equals the one :func:`site_links` reads.
    written: int | None = field(default=None, compare=False, repr=False)


class SiteReadingError(ValueError):
    """The site's converter fails on a page, so the page has no reading of its links."""


#: Where an inline link's or image's destination is empty, as in ``[a]()``: a mark there still finds the link.
#: One written ``<>`` goes unmarked, as a mark anywhere in it makes the site link the brackets.
_EMPTY_DESTINATION = re.compile(r"\]\(\s*(?=\))")
#: An autolink, as the site's converter reads one: its mark goes at its end, as one must start with its scheme.
_AUTOLINK = re.compile(f"{AUTOLINK_RE}|{AUTOMAIL_RE}", re.DOTALL)
#: How the converter writes each character of a mail autolink's address.
_AMP_REFERENCE = re.compile(re.escape(AMP_SUBSTITUTE) + r"#(\d+);")
#: Where an inline link's or image's destination could stand, maybe on the next line, past its quote markers.
_INLINE_DESTINATION = re.compile(r"\]\([ \t]*(?:\n[ \t>]*)?(?:<([^<>\n]+)>|([^)\s]+))")
#: A '[' that may open a link's text: no backslash escapes it, as one in ``\[`` would open display math, and it opens
#: no image, though one after an escaped ``!`` does open a link. It is not ``[]``, which a mark would turn from
#: ``[text][]`` into a full reference, past a quote marker or a comment too. The lookahead lets the scan skip every
#: other character fast.
_LINK_TEXT = re.compile(r"(?=[\\\[])(?<!\\)(?:\\\\)*(?:\\!|(?<!!))\[(?!\])")
#: A '[' as :data:`_LINK_TEXT` reads one, but of an empty text, ``[]``, right before a ``(`` or a comment the page
#: drops, and not right after a ``]`` and maybe one blank, where the site reads ``[x][]`` or ``[x] []``. A mark there
#: places a link written ``[](...)`` at its ``[``, but it can still change the parse, as in ``[x]<!-- c -->[](a.md)``:
#: :func:`site_links` checks a page holding one.
_EMPTY_LINK_TEXT = re.compile(
    r"(?=[\\\[])(?<!\\)(?<!\])(?<!\]\s)(?:\\\\)*(?:\\!|(?<!!))\[(?=\](?:<!--(?:(?!-->)[\s\S])*-->)*\()"
)


def site_links(text: str) -> list[SiteLink]:
    """Each link the site shows on the page an author wrote with *text*, in the order the page shows them.

    The site's converter reads :func:`published_page`, so this is the site's reading, not a prediction of it. To place
    each link back on *text*, a loose scan lists every place a destination could stand, and a mark from the Private Use
    Area goes at the start of each (at the end of an autolink). A link's address carries the mark of the place it was
    written; a reference link carries its definition's. A second mark right after each ``[`` that may open a link's text
    gives the line and column of that ``[``, where today's reader places the link too. A mark no address carries stands
    where the site reads no link: in code, math, raw HTML, a comment or text. A mark that can change the parse, one on
    the line below its ``](`` or ``]:``, in ``<...>``, in ``()`` or in ``[]``, is checked: where the page with its marks
    shows other links, or under other headings, than the page without them, the page is read again without them, each
    put back where it changes nothing. A link the converter writes inside a raw-text element, such as ``<textarea>``, is
    none either, as a browser shows it as text, and a page that can hold no link is not converted. Raises
    :class:`SiteReadingError` for a page the converter fails on, as one nested deeper than it reads.
    """

    if not _may_link(text):
        return []
    places, risky = _link_candidates(text)
    # Where the page shows each link: a second kind of mark goes right after each '[' that may open its text.
    texts = [found.end() for found in _LINK_TEXT.finditer(text)]
    empty = [found.end() for found in _EMPTY_LINK_TEXT.finditer(text)]
    links = _marked_links(text, places, sorted(texts + empty))
    if not risky and not empty:
        return links
    shown = _shown(_marked_links(text, {}, []))
    if _shown(links) == shown:
        return links
    # Some of those marks change the page. Read it with none of them, then put them back, in order, where the page
    # still shows what it shows without marks, so a mark that changes nothing still places its link. A run of marks
    # that changes the page is split in two, so a page with few such marks among many pays few readings.
    kept, kept_texts = _link_candidates(text, risky=False)[0], list(texts)
    links = _marked_links(text, kept, kept_texts)
    if _shown(links) != shown:
        return links
    marks = sorted([(at, False) for at in risky] + [(at, True) for at in empty])
    runs = [marks[: len(marks) // 2], marks[len(marks) // 2 :]]
    while runs:
        run = runs.pop(0)
        if not run:
            continue
        tried = {**kept, **{at: places[at] for at, is_text in run if not is_text}}
        tried_texts = sorted([*kept_texts, *(at for at, is_text in run if is_text)])
        trial = _marked_links(text, dict(sorted(tried.items())), tried_texts)
        if _shown(trial) == shown:
            links, kept, kept_texts = trial, tried, tried_texts
        elif len(run) > 1:
            runs[:0] = [run[: len(run) // 2], run[len(run) // 2 :]]
    return links


def _shown(links: list[SiteLink]) -> list[tuple[str, str | None, str | None]]:
    """What the page shows of *links*: each one's address, title and section, in order."""

    return [(link.href, link.title, link.section) for link in links]


def _marked_links(text: str, places: dict[int, str], texts: list[int]) -> list[SiteLink]:
    """The links :func:`site_links` reads on *text* with a mark at each of *places*, and a text mark at each of
    *texts*."""

    used = set(text)
    free = (chr(point) for point in range(0xE000, 0xF900) if chr(point) not in used)
    opening, closing, text_opening, text_closing = next(free), next(free), next(free), next(free)
    inserts = sorted(
        [(at, 0, index) for index, at in enumerate(places)] + [(at, 1, index) for index, at in enumerate(texts)]
    )
    marked, end = [], 0
    for at, kind_of_mark, index in inserts:
        # A whole number of tab stops long, so each tab after it on its line keeps its stop when the site expands it.
        digits = str(index).zfill(len(str(index)) + (-(len(str(index)) + 2) % _CODE_INDENT))
        left, right = (opening, closing) if kind_of_mark == 0 else (text_opening, text_closing)
        marked += [text[end:at], f"{left}{digits}{right}"]
        end = at
    page = published_page("".join(marked) + text[end:]).removeprefix(PAGE_HEADER)
    text_marks = _TextMarks(re.compile(f"{text_opening}(\\d+){text_closing}"))
    root = _site_tree(page, text_marks)
    mark = re.compile(f"{opening}(\\d+){closing}")
    shown = _shown_anchors(root, f"{opening}{{}}{closing}") if _RAW_TEXT_ELEMENT.search(page) else None
    starts = _line_starts(text)
    at_places = list(places)
    links: list[SiteLink] = []
    section: str | None = None
    for element in root.iter():
        if element.tag == "h1":
            section = None  # the page shows an H1 over what follows, as the loader reads a title
            continue
        if element.tag == "h2":
            section = mark.sub("", _unreferenced(_heading_text(element), mark, text_marks.pattern)).strip()
            continue
        href = element.get("href") if element.tag == "a" else None
        if href is None:
            continue
        # A mail autolink's address is written as references, which the converter's tree held as they are.
        href = text_marks.pattern.sub("", _AMP_REFERENCE.sub(lambda reference: chr(int(reference[1])), href))
        if shown is not None and element.get(_ANCHOR_NUMBER) not in shown:
            # A browser reads what follows a <textarea> or <xmp> as text, up to its end tag, and builds no link there.
            continue
        title = element.get("title")
        marks = list(mark.finditer(href))
        address = mark.sub("", href)
        kind = line = column = span = written = None
        if marks:
            # The mark at the address's start placed it, or at its end for an autolink.
            placing = marks[-1] if marks[0].start() > 0 and marks[-1].end() == len(href) else marks[0]
            at = at_places[int(placing[1])]
            kind = places[at]
            start = at - len(address) if kind == "autolink" else at
            if start >= 0 and text[start : start + len(address)] == address:
                span = (start, start + len(address))
            written = start if span or kind != "autolink" else None
            line, column = _spot(starts, start if span else at)
            if kind == "autolink":
                column = _spot(starts, text.rfind("<", 0, at))[1]
        if (shown_at := text_marks.starts.get(element)) is not None:
            line, column = _spot(starts, texts[shown_at] - 1)
        elif kind == "inline" and (opened := _empty_text(text, at)) is not None:
            line, column = _spot(starts, opened)
        title = None if title is None else mark.sub("", title)
        links.append(SiteLink(address, title, kind, section, line, column, span, written))
    return links


#: A line's quote markers and the blanks around them, from its start.
_QUOTE_PREFIX = re.compile(r"[ \t>]*")


def _empty_text(text: str, at: int) -> int | None:
    """Where the ``[`` stands of an inline link written ``[](...)``, whose destination starts at *at* in *text*: such
    a link's text takes no mark, as ``[]`` opens no text. None where no such link's destination starts there."""

    opened = text.rfind("[](", 0, at)
    found = _INLINE_DESTINATION.match(text, opened + 1) if opened >= 0 else None
    return opened if found is not None and found.start(found.lastindex) == at else None


def _may_link(text: str) -> bool:
    """Whether the page an author wrote with *text* can show a link, so :func:`site_links` need not convert it.

    The site's extensions link only an inline link, written ``](``, a reference link, which needs a definition and
    so a ``]:``, and an autolink. An HTML comment, which the page drops, can bring a ``]`` and a ``(`` together.
    """

    return "](" in text or "]:" in text or "<!--" in text or _AUTOLINK.search(text) is not None


#: The attribute :func:`_shown_anchors` numbers each of the converter's links by.
_ANCHOR_NUMBER = "data-autoform-anchor"


def _shown_anchors(root: Element, number: str) -> set[str]:
    """The number of each of *root*'s links a browser builds from the page the converter wrote from *root*.

    The converter writes the links inside a raw-text element, such as ``<textarea>``, but a browser shows them as
    text: html5lib builds the page as a browser does. Each link of *root* takes an attribute holding *number* filled
    with its index, so two links to one address stay apart, and a link the author wrote as raw HTML, whose number
    holds no character of the page, is none of them.
    """

    for index, anchor in enumerate(root.iter("a")):
        anchor.set(_ANCHOR_NUMBER, number.format(index))
    converter = _link_converter()
    written, tag = converter.serializer(root), converter.doc_tag
    # As Markdown.convert: the page without the element the tree has for its root.
    start, end = written.find(f"<{tag}>"), written.rfind(f"</{tag}>")
    written = written[start + len(tag) + 2 : end] if 0 <= start < end else ""
    for postprocessor in converter.postprocessors:
        written = postprocessor.run(written)
    tree = html5lib.parse(written, treebuilder="etree", namespaceHTMLElements=False)
    return {anchor.get(_ANCHOR_NUMBER) for anchor in tree.iter("a") if anchor.get("href") is not None}


def _heading_text(heading: Element) -> str:
    """*heading*'s text as the page shows it: the tree holds a code span's text as the code escaper wrote it, and
    an entity or inline HTML as a placeholder the converter numbers across the page, which stands here for the raw
    text it holds, so a heading has one name whatever comes before it."""

    return HTML_PLACEHOLDER_RE.sub(_stashed, _tree_text(heading))


def _tree_text(element: Element) -> str:
    text = element.text or ""
    if element.tag == "code":
        text = text.replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")
    return text + "".join(_tree_text(child) + (child.tail or "") for child in element)


def _stashed(placeholder: re.Match[str]) -> str:
    """The raw HTML :func:`_link_converter`'s last reading stashed for *placeholder*."""

    blocks = _link_converter().htmlStash.rawHtmlBlocks
    index = int(placeholder[1])
    return blocks[index] if index < len(blocks) and isinstance(blocks[index], str) else placeholder[0]


def _unreferenced(text: str, *marks: re.Pattern[str]) -> str:
    """*text* without the marks of *marks* the converter wrote as character references, as it writes a mail
    autolink's address, so a heading holding one is named as the page without marks names it."""

    def written(character: str) -> str:
        return re.escape(f"{AMP_SUBSTITUTE}#{ord(character)};")

    digits = "|".join(written(digit) for digit in "0123456789")
    for mark in marks:
        opening, closing = mark.pattern[0], mark.pattern[-1]
        if f"#{ord(opening)};" in text:
            text = re.sub(f"{written(opening)}(?:{digits})+{written(closing)}", "", text)
    return text


def _link_candidates(text: str, *, risky: bool = True) -> tuple[dict[int, str], set[int]]:
    """Where in *text* a link's mark goes, in order, each with the kind of destination there, and which of those
    marks can change how the site reads the page: one on the line below its ``](`` or ``]:``, where it can unmake a
    quote marker, a heading or a list item; one in ``<...>``, where it can unmake an autolink or an HTML tag; and one
    in ``()``, which a title the site cannot close cuts. With *risky* false, those places take no mark, and an
    autolink one of them stood in takes its own.

    A destination the page writes as a comment, ``<!--``, takes none: the site drops it, and a mark would keep it,
    so the page would be read again for nothing."""

    # The scan reads a line break as published_lines writes it; each replacement keeps every offset.
    scanned = _scanned(text)
    places: dict[int, str] = {}
    changing: set[int] = set()
    # A mark before a < that opens no <destination>, as in ](<>), would change how the site reads it. Of
    # _DESTINATION's groups, the third and fourth read a definition's destination; the rest, raw HTML's.
    for pattern, groups, kind in ((_INLINE_DESTINATION, (1, 2), "inline"), (_DESTINATION, (3, 4), "reference")):
        for found in pattern.finditer(scanned):
            group = found.lastindex
            if group in groups and not (group == groups[1] and found[group][0] == "<"):
                at = found.start(group)
                if scanned.startswith("<!--", at - (group == groups[0])):
                    continue
                # A quoted definition's destination on the line below its colon, where that line is the definition's
                # own quote prefix and nothing more, is the quote marker: a mark there would be the destination the
                # site otherwise never reads. A `>` indented past that prefix is text the site may read as one.
                if kind == "reference" and "\n" in scanned[found.start() : at]:
                    own = _QUOTE_PREFIX.match(scanned, found.start())[0].rstrip()
                    if own and scanned[scanned.rfind("\n", 0, at) + 1 :].partition("\n")[0].rstrip() == own:
                        continue
                if group == groups[0] or "\n" in scanned[found.start() : at]:
                    changing.add(at)
                places[at] = kind
    for found in _EMPTY_DESTINATION.finditer(scanned):
        places[found.end()] = "inline"
        changing.add(found.end())
    if not risky:
        places = {at: kind for at, kind in places.items() if at not in changing}
    for found in _AUTOLINK.finditer(scanned):
        # An autolink written as a destination, ](<https://...>), already has its mark.
        if found.start(found.lastindex) not in places:
            places[found.end(found.lastindex)] = "autolink"
    return dict(sorted(places.items())), changing & places.keys()


@lru_cache(maxsize=1)
def _link_converter() -> pymarkdown.Markdown:
    """The site's converter, but with code left unhighlighted: no link depends on Pygments, which is slow.

    ``pymdownx.superfences`` reads the site's highlight settings from the disabled ``pymdownx.highlight`` it
    registers, so it takes the fences the site takes, a ``title``, ``linenums`` or ``hl_lines`` option included. Only
    the highlighter it builds for each fence runs with ``use_pygments`` off.
    """

    converter = site_converter()
    for extension in converter.registeredExtensions:
        if isinstance(extension, HighlightExtension):

            def unhighlighted(
                *args: object, highlighter: type = extension.get_pymdownx_highlighter(), **settings: object
            ) -> object:
                return highlighter(*args, **{**settings, "use_pygments": False})

            extension.get_pymdownx_highlighter = lambda unhighlighted=unhighlighted: unhighlighted
    return converter


@dataclass(frozen=True, slots=True)
class _TextMarks:
    """The marks :func:`site_links` puts after each '[' that may open a link's text, and once the converter has
    read the page, the index of the one each link's text starts with."""

    pattern: re.Pattern[str]
    starts: dict[Element, int] = field(default_factory=dict)


class _Labels(dict):
    """A page's reference definitions, read as if no '[' held a text mark: the mark after a label's '[' is no part of
    the label, so each link finds the definition it finds unmarked."""

    def __init__(self, pattern: re.Pattern[str]) -> None:
        super().__init__()
        self.pattern = pattern

    def __setitem__(self, label: str, value: object) -> None:
        # The converter strips a definition's label, which the mark kept from losing its leading blanks.
        super().__setitem__(self.pattern.sub("", label).strip(), value)

    def __contains__(self, label: object) -> bool:
        return super().__contains__(self.pattern.sub("", label) if isinstance(label, str) else label)

    def __getitem__(self, label: str) -> object:
        return super().__getitem__(self.pattern.sub("", label))


def _site_tree(page: str, text_marks: _TextMarks | None = None) -> Element:
    """The tree the site's converter builds from *page*, after its last tree processor, before it serializes.

    Code is left unhighlighted (:func:`_link_converter`), which changes no link. With *text_marks*, the page's text
    marks are read for no part of a reference label, and taken out right after the inline patterns, so no later step
    reads them; *text_marks* notes each link's first.
    """

    converter = _link_converter()
    converter.reset()
    if text_marks is not None:
        converter.references = _Labels(text_marks.pattern)
    try:
        lines = page.split("\n")
        for preprocessor in converter.preprocessors:
            lines = preprocessor.run(lines)
        root = converter.parser.parseDocument(lines).getroot()
        inline = converter.treeprocessors["inline"]
        for treeprocessor in converter.treeprocessors:
            replaced = treeprocessor.run(root)
            if replaced is not None:
                root = replaced
            if treeprocessor is inline and text_marks is not None:
                _take_text_marks(root, converter.htmlStash, text_marks)
    except Exception as error:
        # As in render_html: a converter that failed midway reads nothing right after.
        _link_converter.cache_clear()
        raise SiteReadingError(f"the site's Markdown converter fails on this page: {error}") from error
    finally:
        if text_marks is not None:
            converter.references = {}
    return root


def _take_text_marks(root: Element, stash: object, text_marks: _TextMarks) -> None:
    """Note the text mark each link's text starts with, then take every text mark out of the tree and the raw HTML,
    so the table of contents, attribute lists and :func:`_shown_anchors` read the page as written."""

    pattern = text_marks.pattern
    first = pattern.pattern[0]

    def unmarked(value: str | None) -> str | None:
        if value is None or first not in value:
            return value
        return type(value)(pattern.sub("", value)) if isinstance(value, AtomicString) else pattern.sub("", value)

    for element in root.iter():
        if element.tag == "a" and element.text and (found := pattern.match(element.text)):
            text_marks.starts[element] = int(found[1])
        element.text, element.tail = unmarked(element.text), unmarked(element.tail)
        for name, value in element.items():
            if first in value:
                element.set(name, unmarked(value))
    stash.rawHtmlBlocks = [unmarked(block) if isinstance(block, str) else block for block in stash.rawHtmlBlocks]


#: The sections that list an article's dependencies. The site shows them in
#: its own form in the article's box, so they are not published as written.
DEPENDENCY_SECTIONS = frozenset({"depends on", "proof depends on"})

#: The boxes a leaf article's statement and the sections after it are
#: published in, on the page of the article that contains it.
STATEMENT_BOX = "bp-thmcontent"
NOTES_BOX = "bp-thmnotes"

#: What render writes at the top of every page an author wrote, in place of
#: the page's frontmatter. MkDocs takes it for the page's metadata, so no key
#: an author wrote reaches the theme, which prints metadata unescaped, and
#: MkDocs reads no leading line of the page as metadata either.
PAGE_HEADER = "---\n{}\n---\n"

#: What stands for a fenced block in the text :func:`_without_comments` reads:
#: ``pymdownx.superfences`` leaves one line in the paragraph for each. It is a
#: line break to :meth:`str.splitlines`, so no line of a page holds it.
_FENCED_BLOCK = "\x1e"

#: What :func:`_run_without_comments` reads for a line break where the site
#: starts a new block, and between two runs of backticks that taking a comment
#: out brought together, so they pair as they did apart. No code span runs past
#: either, and both are line breaks to :meth:`str.splitlines` too.
_BLOCK_BREAK = "\x1d"
_RUNS_APART = "\x1c"

#: What the page reads past in Markdown outside code blocks, left to right: a
#: backslash before a backslash or a backtick, so an even run of backslashes
#: leaves the backtick after it free to open a code span and an odd one escapes
#: it; a code span as Python-Markdown's backtick pattern pairs one, which may
#: open with part of a longer run, within a paragraph; or an HTML comment with
#: its end, which crosses no fenced block. A span opens only where its run
#: starts or after an escaped backtick: where every length from the run's start
#: pairs with nothing, none from later in the run can. Its text is read a run
#: of backticks or of other characters at a time.
_PAGE_CODE_OR_COMMENT = re.compile(
    rf"\\[\\`]|(?:(?<!`)|(?<=\\`))(`+)(?:[^`\n{_BLOCK_BREAK}{_RUNS_APART}]++|\n(?![ \t]*\n)|`++)+?(?<!`)\1(?!`)"
    rf"|<!--[^{_FENCED_BLOCK}]*?-->"
)


def published_lines(text: str) -> str:
    """``text`` with every line break :meth:`str.splitlines` reads written as
    ``\\n``, and ending in one.

    The site edits articles a line at a time and writes them back this way,
    so a form feed or U+2028, which Python-Markdown reads as text, is a line
    break by the time the page is converted. Checking this text, rather than
    the bytes in the vault, checks the lines the page has."""

    return "".join(f"{line}\n" for line in text.splitlines())


def published_page(text: str) -> str:
    """The page render publishes for a page an author wrote with ``text``:
    :data:`PAGE_HEADER`, then the page with its frontmatter, as
    :func:`frontmatter_end` reads it, left as blank lines, so each line is
    three below its line in the file, and without the HTML comments outside
    code, as :func:`published_lines` writes it.

    A comment in a code span or a fenced or indented code block is shown as
    typed, so it stays, as does a comment that never closes, which check
    warns about.
    """

    # A byte-order mark would sit after render's header, where MkDocs no longer strips it.
    lines = text.removeprefix("\ufeff").splitlines()
    start = _page_start(lines)
    return PAGE_HEADER + "\n" * start + published_lines(_without_comments(lines[start:]))


def _page_start(lines: list[str]) -> int:
    """The first line after the frontmatter, as :func:`frontmatter_end` reads it."""

    start = frontmatter_end(lines)
    if start == len(lines) and (start < 2 or lines[-1].strip() != "---"):
        return 0  # a first line of --- that nothing closes is no frontmatter
    return start


def _without_comments(body: list[str], *, keep_lines: bool = False) -> str:
    """``body`` joined with ``\\n``, without the HTML comments outside code.

    A comment in a code span or a fenced or indented code block is shown as
    typed, so it stays, as does a comment that never closes, and what
    :func:`_run_without_comments` keeps after a join. With ``keep_lines``, a
    comment leaves its line breaks, so every line stays where it was.
    """

    fenced: set[int] = set()
    continued: set[int] = set()
    masked = _mask_fences_and_comments(body, set(), unclosed_fence_is_text=True, fenced=fenced, continued=continued)
    # A line that opens a comment and holds nothing else is blank once masked,
    # but indented as code it may open or close a code block, which shows the
    # comment as typed. A line inside a comment opened earlier stays hidden.
    for index, line in enumerate(body):
        if index not in fenced and index not in continued and not masked[index].strip():
            if line.lstrip().startswith("<!--") and _indent(line) >= _CODE_INDENT:
                masked[index] = line
    indented: set[int] = set()
    _mask_indented_code(masked, indented)
    breaks = _block_breaks(body, fenced, indented) if any("<!--" in line for line in body) else set()

    kept: list[str] = []
    for in_code, run in groupby(enumerate(body), key=lambda numbered: numbered[0] in indented):
        lines = list(run)
        if in_code:
            kept.append("\n".join(line for _, line in lines))
        else:
            kept.append(_run_without_comments(lines, fenced, breaks, keep_lines))
    return "\n".join(kept)


def _block_breaks(lines: list[str], fenced: set[int], indented: set[int]) -> set[int]:
    """The index of each of a page's ``lines`` that the site reads in a block
    apart from the line above it, so that no code span runs onto it.

    The blocks are :func:`text_blocks`', read as the site reads the page: a
    fenced block stands in the paragraph around it, and a ``#`` after a space
    is text. The site reads raw HTML before any block or code span, a comment
    from a ``<!--`` outside fenced blocks to the next ``-->``, so one in a code
    span or in indented code opens a comment too. A comment so read that opens
    a line, after at most three spaces, is a block of its own, and what follows
    its end starts another.
    """

    comments: list[tuple[int, int, int]] = []
    opened: tuple[int, int] | None = None
    for index, line in enumerate(lines):
        at = 0
        while index not in fenced and (at := line.find("<!--" if opened is None else "-->", at)) >= 0:
            if opened is None:
                opened, at = (index, at), at + 4
                continue
            first, start = opened
            before = lines[first][:start]
            if not before.strip() and _indent(before) < _CODE_INDENT:
                comments.append((first, index, at + 3))
            opened, at = None, at + 3
    view: list[str] = []
    for index, line in enumerate(lines):
        content = _unquoted(line)[0]
        if index in fenced:
            line = "x"
        elif index in indented:
            line = ""
        elif re.match(r" {1,3}#", content):
            line = line[: len(line) - len(content)] + content.replace("#", "\\#", 1)
        view.append(line)
    starts = {0}
    for first, last, column in comments:
        view[first:last] = [""] * (last - first)
        view[last] = lines[last][column:]
        starts.add(first)
    breaks = set(range(1, len(lines)))
    bounds = [*sorted(starts), len(lines)]
    for begin, end in pairwise(bounds):
        for start, stop in text_blocks(view[begin:end]):
            breaks.difference_update(range(begin + start + 1, begin + stop))
    return breaks


def _run_without_comments(lines: list[tuple[int, str]], fenced: set[int], breaks: set[int], keep_lines: bool) -> str:
    """The numbered ``lines``, outside any indented code block, joined without
    the comments :func:`_without_comments` leaves out.

    Code spans are paired as the site pairs them, within the blocks it reads,
    and a comment outside one comes out. A line in ``breaks`` starts a new
    block. A fenced block stays in the paragraph around it as one line, as
    superfences leaves it, so a span can run across it. Taking a comment out
    joins the text either side of it, and the site pairs backticks across the
    join, so the text is read again until no comment is left outside a span.
    But what taking one out brings together reads as it did apart: a ``<!--``
    it formed stays, a backslash it brought up to a backtick or a backslash
    escapes nothing, and two runs of backticks it joined pair as the runs they
    were, so no span holds both. What the site would then read differently
    stays, for check to name.
    """

    if not any("<!--" in line for _, line in lines):
        return "\n".join(line for _, line in lines)
    # One entry per character read, and what that character publishes: a fenced block's lines for its stand-in.
    read: list[str] = []
    shown: list[str] = []
    for position, (number, line) in enumerate(lines):
        if position and number in fenced and lines[position - 1][0] in fenced:
            shown[-1] += f"\n{line}"
            continue
        if position:
            read.append(_BLOCK_BREAK if number in breaks else "\n")
            shown.append("\n")
        read.extend(_FENCED_BLOCK if number in fenced else line)
        shown.extend([line] if number in fenced else line)
    gone = [False] * len(read)
    while True:
        # What is left to read, and where each character of it was. Two runs of backticks a removal brought
        # together read as the runs they were, with a character the page reads as text between them.
        left: list[int | None] = []
        for index, out in enumerate(gone):
            if not out:
                if read[index] == "`" and left and read[left[-1]] == "`" and index - left[-1] > 1:
                    left.append(None)
                left.append(index)
        text = "".join(_RUNS_APART if index is None else read[index] for index in left)
        comments: list[tuple[int, int]] = []
        at = 0
        while (found := _PAGE_CODE_OR_COMMENT.search(text, at)) is not None:
            start, end = found.span()
            # A `<!--` that only a removal brought together is no author's comment, and a backslash a removal brought
            # up to the character after it escapes nothing: the page reads past each as it did before the removal.
            if (found[0][0] == "\\" and left[start + 1] - left[start] != 1) or (
                found[0].startswith("<!--") and left[start + 3] - left[start] != 3
            ):
                at = start + 1
                continue
            if found[0].startswith("<!--"):
                comments.append((start, end))
            at = end
        if not comments:
            break
        for start, end in comments:
            for index in left[start:end]:
                if index is not None:
                    gone[index] = True
    return "".join(text for text, out in zip(shown, gone) if not out or (keep_lines and text == "\n"))


def _comments_blanked(lines: list[str]) -> list[str]:
    """``lines`` with the comments :func:`published_page` leaves out blanked, each line where it was."""

    if not any("<!--" in line for line in lines):
        return list(lines)
    return _without_comments(lines, keep_lines=True).split("\n")


def published_markdown(text: str) -> list[tuple[str, str]]:
    """Each piece of the article ``text`` the site can publish, with the
    Markdown it is converted in: the page MkDocs reads from its file, and the
    statement and notes a leaf's boxes show on its chapter page. ``text`` is
    :func:`published_page` text; the renderer publishes these same pieces,
    so check reads an article as the site does."""

    # MkDocs reads the header off, and the blank lines after it.
    page = text.removeprefix(PAGE_HEADER).lstrip("\n")
    pieces = [(page, page)]
    parts = statement_and_notes(text)
    alone = converted_alone(*parts)
    for part, box in zip(parts, (STATEMENT_BOX, NOTES_BOX), strict=True):
        if part:
            pieces.append((part, part if alone else "\n".join(boxed(part, box))))
    return pieces


def converted_alone(*parts: str) -> bool:
    """Whether render converts a statement and its notes on their own before
    boxing them: when either holds a "<", which the box's HTML reading could
    take for a tag."""

    return any("<" in part for part in parts)


def boxed(part: str, box: str) -> list[str]:
    """The lines that publish ``part`` as Markdown in a ``<div>`` of class
    ``box`` on a page."""

    return [f'<div class="{box}" markdown="1">', "", part, "", "</div>"]


def statement_and_notes(text: str) -> tuple[str, str]:
    """A leaf article's statement and the sections after it, as the site
    publishes them in the article's box.

    The statement is :func:`article_parts`'s, the span the audit reads. The
    dependency sections are dropped, since the box shows the DAG in its
    metadata line, and the headings in both parts are demoted below the
    chapter page's. Otherwise each part is the author's Markdown, less the
    blank lines around it and each section's body, so an indented first line
    is code in the box as in the vault."""

    parts = article_parts(text)
    notes = "\n\n".join(
        f"{section.heading}\n\n{section.body}".rstrip()
        for section in parts.sections
        if section.title.casefold() not in DEPENDENCY_SECTIONS
    )
    return _demote_headings(parts.statement), _demote_headings(notes)


def statement_code(statement: str) -> str | None:
    """What a published statement shows as code, for check's and render's
    warning (#598): ``a code block`` for a fenced or indented one, else the
    first code span's text in backticks, else a raw ``<code>`` or ``<pre>``
    element; None when it shows no code. Spans are
    read a block at a time, as the page reads them, so one can wrap. A
    comment shows nothing, so only code blanks a line here."""

    lines: list[str] = []
    in_comment = False
    for line in statement.splitlines():
        line, in_comment = strip_line_comments(line, in_comment)
        lines.append(line)
    masked = mask_code_and_comments(lines)
    if masked != lines:
        return "a code block"
    for start, stop in text_blocks(masked):
        for match in _CODE_SPAN.finditer("\n".join(masked[start:stop])):
            if match.group(1):
                # On one printable line, and short, since a warning quotes it.
                code = "".join(char if char.isprintable() else "?" for char in " ".join(match.group(2).split()))
                return f"`{code[:57]}...`" if len(code) > 60 else f"`{code}`"
    # Raw HTML the site passes through as code.
    if _RAW_CODE.search("\n".join(masked)):
        return "a raw <code> or <pre> element"
    return None


def outside_fences(text: str, transform, *, page: bool = False, joined: bool = False) -> str:
    """Apply *transform* to every line that is not inside a code fence.

    Fences are read with the comments the site leaves out blanked, as
    :func:`published_page` finds them: a fence line inside a comment opens
    nothing, and a ``<!--`` in a code span or a code block, or one that never
    closes, hides no fence. A *page*'s frontmatter, which the site does not
    read as Markdown, takes no part in that reading. With *joined*, the lines
    of each block :func:`text_blocks` finds go to *transform* together, joined
    with ``\\n``, so a link that wraps across them is read whole. A block that
    holds a comment still goes a line at a time: a backtick in the comment,
    which the site never reads, could pair with one on the next line.
    """
    lines = text.splitlines()
    start = _page_start(text.removeprefix("\ufeff").splitlines()) if page else 0
    shown = [""] * start + _comments_blanked(lines[start:])
    fenced: set[int] = set()
    masked = _mask_fences_and_comments(shown, set(), fenced=fenced, comments=False)
    stops = (
        {
            first: stop
            for first, stop in text_blocks(_mask_indented_code(masked, set()))
            if lines[first:stop] == shown[first:stop]
        }
        if joined
        else {}
    )
    out: list[str] = []
    index = 0
    while index < len(lines):
        stop = stops.get(index, index + 1)
        piece = "\n".join(lines[index:stop])
        out.append(piece if index in fenced else transform(piece))
        index = stop
    return "\n".join(out) + ("\n" if text.endswith("\n") else "")


def _demote_headings(text: str) -> str:
    def demote(line: str) -> str:
        heading = HEADING.match(line)
        if heading is None:
            return line
        level = min(len(heading.group(1)) + 4, 6)
        return f"{'#' * level} {heading.group(2)}"

    return outside_fences(text, demote)


def markdown_anchors(path: Path) -> set[str]:
    """Return the heading anchors MkDocs will publish for ``path``.

    The anchors come from running the configured renderer and reading the IDs
    back out of its HTML, rather than from predicting what it would do. Heading
    IDs depend on far more than the heading line: whether the heading sits in a
    blockquote or a list item, whether a raw HTML block swallows it, how
    ``attr_list`` treats an escaped brace, and what ``arithmatex`` leaves behind
    for the slugger. Every approximation of that got some of them wrong in both
    directions, rejecting fragments that resolve and accepting fragments absent
    from the page.
    """

    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        return set()
    lines = text.splitlines()
    # MkDocs strips YAML frontmatter before Markdown ever sees it, so those
    # lines cannot contribute headings. Caching by this exact content observes
    # edits immediately without relying on filesystem timestamp resolution.
    body = "\n".join(lines[frontmatter_end(lines) :])
    return set(_anchors_from_body(body))


@lru_cache(maxsize=128)
def _anchors_from_body(body: str) -> frozenset[str]:
    try:
        rendered = render_html(body)
    except Exception:
        # A document the renderer cannot process publishes no anchors we can
        # promise, so report none rather than guess at them.
        return frozenset()
    return frozenset(html.unescape(found) for found in _HEADING_ID.findall(rendered))


#: Views earlier renders wrote at the blueprint root, which render no longer writes.
RETIRED_VIEWS = frozenset({"dependencies.html", "graph.html", "progress.md"})
#: Views generated at the blueprint root. Render omits the vault's copies: it
#: writes the current views itself and drops stale copies of the retired ones.
GENERATED_VIEWS = RETIRED_VIEWS | {
    "dependencies.md",
    # The vault keeps its own Obsidian-readable copy; the site builds one.
    "structure.md",
}


def blueprint_root(path: str | Path) -> Path:
    """The directory ``path`` names, as `directory_path` gives it, or as written, made absolute."""

    given = Path(path).expanduser()
    return directory_path(given) or given.absolute()


def local_target_issue(
    source_path: Path,
    target: str,
    boundary: Path,
    *,
    label: str,
    unpublished: tuple[Path, ...] = (),
    accepted: Mapping[Path, frozenset[str] | None] | None = None,
) -> tuple[str, str] | None:
    """Return ``(code, reason)`` when a local link does not resolve, or names a path render omits.

    ``source_path`` is the file containing the link, ``boundary`` the directory
    the link may not escape, and ``unpublished`` the folders render leaves out.
    A link to one of ``accepted``, files render leaves out but whose links it
    publishes as their text, is fine, though not with a fragment that names
    none of the anchors it maps the file to. External schemes are the reader's
    problem and are reported as fine. A fragment on a Markdown target must
    name a real heading.
    """

    try:
        split = urlsplit(target)
    except ValueError:
        return f"malformed-{label}-url", f"{label} link is not a valid URL: {target!r}"
    scheme = split.scheme.casefold()
    if scheme in EXTERNAL_SCHEMES:
        return None
    if scheme:
        return f"unsupported-{label}-link", f"{label} link uses unsupported scheme: {target!r}"
    if split.netloc:
        return f"unsupported-{label}-link", f"{label} link uses a network location: {target!r}"

    raw_path = unquote(split.path)
    if "\x00" in raw_path:
        return f"malformed-{label}-link", f"{label} link contains an invalid path: {target!r}"
    boundary = boundary.resolve()
    # The path the link spells, after its `..` steps. One that leaves the
    # blueprint escapes it, and nothing outside is looked at.
    spelled = Path(os.path.normpath(source_path.parent.resolve() / raw_path))
    if Path(raw_path).is_absolute() or not is_within(spelled, boundary):
        return f"{label}-escapes-blueprint", f"{label} link escapes the blueprint: {target!r}"
    if spelled.parent == boundary and spelled.name in GENERATED_VIEWS:
        return f"generated-{label}-target", f"{label} link names a generated view, which render omits: {target!r}"
    if any(is_within(spelled, folder) for folder in unpublished):
        reason = f"{label} link names an unpublished folder, which render omits: {target!r}"
        return f"unpublished-{label}-target", reason
    # A `..` after a name, as in `nope/../idea.md`, resolves only where that
    # name exists, which the copy cannot say for a folder it leaves out, so
    # such a spelling takes the checks below.
    steps = Path(raw_path).parts
    leading = next((index for index, step in enumerate(steps) if step != ".."), len(steps))
    if accepted and spelled in accepted and ".." not in steps[leading:]:
        anchors = accepted[spelled]
        if split.fragment and anchors is not None and unquote(split.fragment) not in anchors:
            return f"{label}-anchor-not-found", f"{label} link fragment does not resolve: {target!r}"
        return None
    candidate = resolved_path(source_path.parent / raw_path if raw_path else source_path)
    if candidate is None:
        return f"{label}-not-found", f"{label} link does not resolve to a file: {target!r}"
    if not is_within(candidate, boundary):
        return f"{label}-escapes-blueprint", f"{label} link escapes the blueprint: {target!r}"
    # Render resolves links in a copy of the vault that has no hidden paths and no
    # symbolic links, so a link on a page it publishes breaks when the path it spells
    # is hidden. A link naming a hidden part that its `..` steps leave again, as
    # `.x/../paper.md` does, is refused too: nothing needs one, and render opens
    # coverage evidence in its copy, which has no `.x`. Only a repository link
    # reaches a hidden note under `sources/`, which render writes once it
    # verifies the commit; that link resolves only once the note is committed,
    # so it is reported too, and `check` only warns about it.
    named = any(part.startswith(".") and part != ".." for part in Path(raw_path).parts)
    if named or _is_hidden_path(spelled, boundary):
        return f"hidden-{label}-target", f"{label} link names a hidden path, which render omits: {target!r}"
    # Before Python 3.14, `Path.is_file` raises under an unreadable directory.
    if not os.path.isfile(candidate):
        return f"{label}-not-found", f"{label} link does not resolve to a file: {target!r}"
    if split.fragment and candidate.suffix.casefold() == ".md":
        fragment = unquote(split.fragment)
        if fragment not in markdown_anchors(candidate):
            return f"{label}-anchor-not-found", f"{label} link fragment does not resolve: {target!r}"
    return None


def mask_fences_and_comments(lines: list[str]) -> list[str]:
    """Return ``lines`` with fenced blocks and HTML comments blanked.

    This is how the graph and the audit agree on which headings and links an
    article has. A fence without a closing line is read as plain text, so it
    hides nothing here. A one-article page draws it the same way, but a chapter
    page can pair it with a later article's fence, so the audit reports it as
    ``unclosed-code-fence``.
    """

    return _mask_fences_and_comments(lines, set(), unclosed_fence_is_text=True)


def first_unclosed_fence(lines: list[str]) -> int | None:
    """Return the index of the first fence line that never closes, if any.

    Comments are read as :func:`outside_fences` reads them, so a fence render
    reads on to the end is one this finds.
    """

    unclosed: set[int] = set()
    _mask_fences_and_comments(
        _comments_blanked(lines),
        set(),
        unclosed_fence_is_text=True,
        unclosed_openers=unclosed,
        comments=False,
    )
    return min(unclosed, default=None)


def mask_code_and_comments(lines: list[str]) -> list[str]:
    """Return :func:`mask_fences_and_comments` with indented code blocks blanked too."""

    return _mask_indented_code(mask_fences_and_comments(lines), set())


def _mask_fences_and_comments(
    lines: list[str],
    hidden: set[int],
    *,
    unclosed_fence_is_text: bool = False,
    unclosed_openers: set[int] | None = None,
    fenced: set[int] | None = None,
    continued: set[int] | None = None,
    comments: bool = True,
) -> list[str]:
    fenced = set() if fenced is None else fenced
    # The lines that start inside a comment opened on an earlier line.
    continued = set() if continued is None else continued
    masked: list[str] = []
    fence: tuple[str, int] | None = None
    in_comment = False
    # Whether every backtick above in this paragraph paired on its own line, so
    # the next line starts outside any code span. Only a blank line outside a
    # comment starts afresh: a span cannot run past one, while the site can
    # keep a fence, or a comment the page never opened, inside the paragraph.
    spans = True
    # Where the open fence began and the comment state there, to go back to
    # when the fence turns out to have no closing line.
    opened: tuple[int, bool] = (0, False)
    # Per fence character, the shortest opener known to find no closing line.
    # A later one at least as long cannot close either.
    unclosed: dict[str, int] = {}
    index = 0
    while index < len(lines) or (fence is not None and unclosed_fence_is_text):
        if index == len(lines):
            # Read on from the fence's first line as text.
            unclosed[fence[0]] = fence[1]
            if unclosed_openers is not None:
                unclosed_openers.add(opened[0])
            index, in_comment = opened
            del masked[index:]
            hidden.difference_update(range(index, len(lines)))
            fenced.difference_update(range(index, len(lines)))
            continued.difference_update(range(index, len(lines)))
            fence = None
            continue
        raw = lines[index]
        if fence is not None:
            # A fence closes on the raw line: `<!--` inside a code block is
            # literal text, not the start of a comment. The closing delimiter
            # belongs to the block, so it is hidden along with the body.
            match = FENCE_CLOSE.match(raw)
            if match is not None:
                marker = match.group(1)
                if marker[0] == fence[0] and len(marker) >= fence[1]:
                    fence = None
            hidden.add(index)
            fenced.add(index)
            masked.append("")
            index += 1
            continue
        opened_in_comment = in_comment
        if opened_in_comment:
            continued.add(index)
        line, in_comment = strip_line_comments(raw, in_comment, spans=spans) if comments else (raw, False)
        match = FENCE.match(line)
        if match is not None and len(match.group(1)) < unclosed.get(match.group(1)[0], len(line) + 1):
            marker = match.group(1)
            fence = (marker[0], len(marker))
            opened = (index, opened_in_comment)
            hidden.add(index)
            fenced.add(index)
            masked.append("")
            index += 1
            continue
        # A line shows nothing either because the author left it empty or
        # because a comment covers it. Only the second belongs to a construct.
        if not line.strip() and (opened_in_comment or raw.strip()):
            hidden.add(index)
        if not raw.strip(" \t"):
            spans = spans or not in_comment
        elif spans and "`" in line:
            spans = not _leaves_a_span_open(raw, opened_in_comment, in_comment)
        masked.append(line)
        index += 1
    return masked


def _mask_indented_code(lines: list[str], hidden: set[int]) -> list[str]:
    masked = list(lines)
    in_list = False
    index = 0
    while index < len(masked):
        line = masked[index]
        if not line.strip():
            index += 1
            continue
        if _indent(line) < _CODE_INDENT:
            # This line sets the context every following indented line is read
            # against, and it stays set across the blank lines that separate a
            # list item from its continuation paragraphs.
            in_list = _LIST_ITEM.match(line) is not None
            index += 1
            continue
        # Indented content is a code block only outside a list, and only where
        # it does not continue the paragraph directly above it.
        if in_list or (index > 0 and masked[index - 1].strip()):
            index += 1
            continue
        end = index
        while end < len(masked) and (
            not masked[end].strip() or _indent(masked[end]) >= _CODE_INDENT
        ):
            end += 1
        # Blank lines trailing the block separate it from whatever follows, so
        # they end a table or paragraph as any other blank line does.
        body = end
        while body > index and not masked[body - 1].strip():
            body -= 1
        for inside in range(index, body):
            hidden.add(inside)
            masked[inside] = ""
        index = end
    return masked


def _indent(line: str) -> int:
    expanded = line.expandtabs(_CODE_INDENT)
    return len(expanded) - len(expanded.lstrip(" "))


def _unwrap_target(target: str) -> str:
    if target.startswith("<") and target.endswith(">"):
        return target[1:-1]
    return target


def _is_hidden_path(path: Path, boundary: Path) -> bool:
    """Whether a part of *path* below *boundary* starts with ".", so render omits it (capture's `_is_hidden`)."""
    return is_within(path, boundary) and any(part.startswith(".") for part in path.relative_to(boundary).parts)


def relative_link(target: Path, output: Path, link_extension: str) -> str:
    """Relative link from the page at *output* to *target*, with its suffix swapped."""
    relative = Path(os.path.relpath(resolve(target), resolve(output).parent))
    if not relative.name:
        # The page's own directory is ``.``, which has no name to take a suffix.
        return quote(relative.as_posix(), safe="/")
    return quote(relative.with_suffix(link_extension).as_posix(), safe="/")

__all__ = [
    "EXTERNAL_SCHEMES",
    "FENCE",
    "FENCE_CLOSE",
    "FORMULA_CLASS",
    "GENERATED_VIEWS",
    "HEADING",
    "INLINE_CODE",
    "NOTES_BOX",
    "PAGE_SUFFIXES",
    "RETIRED_VIEWS",
    "SITE_EXTENSIONS",
    "SITE_EXTENSION_CONFIGS",
    "STATEMENT_BOX",
    "ArticleParts",
    "ArticleSection",
    "article_parts",
    "Content",
    "boxed",
    "converted_alone",
    "content",
    "blueprint_root",
    "content_lines",
    "directory_path",
    "frontmatter_end",
    "has_substance",
    "is_placeholder",
    "link_definitions",
    "link_destinations",
    "link_targets",
    "local_target_issue",
    "markdown_anchors",
    "PublishedTable",
    "markdown_links",
    "outside_fences",
    "PAGE_HEADER",
    "published_markdown",
    "published_page",
    "mask_code_and_comments",
    "mask_fences_and_comments",
    "published_tables",
    "QuotedDestination",
    "quoted_destinations",
    "reference_images",
    "reference_links",
    "relative_link",
    "render_html",
    "render_tree",
    "rendered_visible_text",
    "resolved_path",
    "Retargeted",
    "retarget_links",
    "site_converter",
    "statement_and_notes",
    "text_blocks",
    "title_text",
    "name_text",
    "page_title",
    "header_title",
    "yaml_string",
    "strip_line_comments",
    "first_unclosed_fence",
    "only_links",
    "visible_prose",
]
