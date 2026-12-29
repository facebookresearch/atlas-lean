# The published site

`autoform render` turns a blueprint into the source of a website, which MkDocs then builds.
This page says what the website holds. The [CLI reference](../README.md#publishing) gives
the commands, and the
[publication contract](runtime-and-publication.md#publication-contract) says which inputs
render refuses and when it replaces an existing site.

## Rendered pages

A statement appears on its chapter's page, with a source link for each `lean`
name when the site links the repository. `dependencies/map/` is one zoomable map
of the project, which shows a result's statement and, on a click, its local
graph. The old dependency pages redirect to the book. `dependencies.json` and
the data under `dependencies/` are internal, and their schemas may change.

Mermaid diagrams are drawn in strict mode with plain-text labels: links to URLs
work, but click callbacks and HTML labels do not.

`mkdocs.yml` needs `docs_dir: site-src`, `md_in_html`, a `pymdownx.superfences` mermaid
fence, and render's `javascripts/mathjax.js` and `javascripts/blueprint-mermaid.js` in place
of the libraries they load. The
[example project's](../../tests/fixtures/cabannes-thesis-project/mkdocs.yml) has them all.

## Files render writes

These paths belong to render, which publishes its own file instead of the blueprint's. A
folder at one of them, or a file where one of their folders goes, stops `render`, and
`check` warns about it.

- At the root: `SUMMARY.md`, `structure.md`, `publication.json`,
  `dependencies.md` and `dependencies.json`. The old views `dependencies.html`,
  `graph.html` and `progress.md` are not published either.
- The pages under `dependencies/`, and each chapter's page, built from its article.
- `assets/autoform.svg`.
- `javascripts/`: `mathjax.js`, `blueprint-mermaid.js`, `blueprint-dag.js` and
  `project-map.js`.
- `stylesheets/`: `blueprint.css`, `blueprint-dag.css` and `project-map.css`.

Besides Markdown pages, a blueprint publishes only `.png`, `.jpg`, `.jpeg`, `.gif`, `.webp`,
`.avif`, `.bmp`, `.ico`, `.pdf`, `.txt`, `.csv`, `.json`, `.bib`, `.tex` and `.lean` files.
`check` and `render` warn about any other, such as an `.html` or `.svg` file. Left out
without a warning are hidden files, Obsidian `.canvas` files, a top-level `templates/`
folder, [pinned name lists](pinned-names.md) and [`links/`](links.md). At a verified commit,
`sources/` publishes only notes and images and links its other files in the repository. A
link to a file the site leaves out keeps only its text.

Is a file missing? [`publication.json`](runtime-and-publication.md#publication-contract)
says where each one went, or why it was left out: look up its path, or its folder's.

## MathJax

`javascripts/mathjax.js` loads MathJax 3.2.2, pinned, with the packages base,
ams, noundefined, boldsymbol, mathtools, braket, mhchem and amscd (`CD`
diagrams). The project's own notation goes in `blueprint/tex-macros.json`,
written as MathJax's `tex.macros` is: a name maps to a body,
`[body, arguments]`, or `[body, arguments, default]`.

The articles on a page share one TeX input, so commands that reach past their
own formula are turned off: `\label`, `\mmlToken`, `\DeclareMathOperator`,
`\mathtoolsset`, and mathtools' paired-delimiter and tag-form commands. No macro
may take one of their names. No other package is loaded: not cancel, bbox,
enclose, color, html, unicode, action, newcommand, extpfeil, verb or bussproofs.
All their commands, and `\def`, `\require` and `\href`, show in red and do
nothing, however a formula or macro reaches them. `check` warns about a formula
that defines a command or uses one that is turned off.

Only formulas Markdown marks, such as `$...$`, are typeset. An inline formula wider than its
paragraph is cut at the edge, so write it as a display, which scrolls.

## Subdirectory projects

Pass a Lake project in a subdirectory, such as `v1/`, as `--lean-root v1` to
`check`, `audit` and `render`; links name paths from the repository's top level.
