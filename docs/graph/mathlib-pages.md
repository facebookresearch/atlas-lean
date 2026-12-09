# Mathlib pages

The full website, kept as the workflow's `blueprint-site-full` artifact for
hosting outside GitHub Pages, has a page for every Mathlib module of the graph's
[Mathlib layer](../mathlib-layer.md), grouped by the topics of
`scripts/taxonomy.json`, and links the ATLAS statements to the Mathlib
declarations they use. `scripts/build_mathlib_pages.py` writes it from the built
website and the layer's `mathlib-graph` artifact of the same revision. These
pages are build outputs, never committed: about 1 GB of HTML. GitHub Pages gets
them too, stored gzipped ([The GitHub Pages
copy](../infra/website.md#the-github-pages-copy)).

## What a page shows

Each declaration of a module gets a block, in source order: its kind, name,
source line at the pinned Mathlib, signature and docstring; the declarations its
statement and its proof use (the layer's edges); the declarations and the ATLAS
pages that use it, counted by statement or proof use, up to 20 of each shown;
and the ATLAS page that credits it with `mathlib: true`, if any. Used instances
are listed by name, without links. Docstrings are rendered as Markdown with the
website's formulas, without raw HTML, keeping only `http`, `https` and `mailto`
links.

| Path | Page |
|---|---|
| `mathlib/index.html` | the Mathlib pages' home: subjects with their counts |
| `mathlib/<Subject>/[<field>/[<subfield>/...]]index.html` | a subject, field or subfield (at any depth) of the taxonomy |
| `mathlib/<Subject>/<field>/[<subfield>/...]<topic>/index.html` | a topic with several modules |
| `mathlib/<Module>.html` | a module, named without its `Mathlib.` prefix (`mathlib/Topology.Basic.html`) |
| `mathlib/outside/index.html` | the modules that `mathlib_exclusions` keeps out of the taxonomy |
| `mathlib/<route>/index.html` | a notice where an index page moved away ([Moved index pages](#moved-index-pages)) |

A topic with one module has no page of its own: the module's page carries the
topic's title. A topic or folder that also has an ATLAS folder page links to it.
A declaration's anchor is its exact name (`#Finset.sum_comm`), percent-encoded
in links; every other `id` on these pages starts with `_`.

## Linking to a Mathlib declaration

A Mathlib declaration is identified by the pinned Mathlib revision and its exact
name, the `name` of a row of the layer's `nodes.jsonl.gz`. Data that names one
stores the name in a field `mathlib` and the revision in `mathlib_rev`; no other
identifier or URL is stored.

Page prose links to the declaration's source line at the pinned revision, with
its exact name as the link's title:

```markdown
[double sums](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean#L120 "Finset.sum_comm")
```

`python scripts/mathlib_link.py GRAPH NAME...` prints such links from the
`mathlib-graph` artifact and refuses a name that is not a node. The address
works on every website, with or without Mathlib pages. Do not link with a custom
`mathlib:` scheme, which Autoform refuses to publish, or with the Mathlib
documentation's lookup address, which fails for declarations renamed since the
pin.

## What the build changes in the ATLAS pages

- A link titled with a declaration whose address is exactly that declaration's
  source line at the pinned revision points to its Mathlib page. One that
  disagrees with its title is reported and left as written; a pull request's
  build (`--strict-links`) fails on it ([GitHub Actions and
  publication](../infra/website.md#github-actions-and-publication) says when a
  pull request builds the website).
- The links Autoform's Lean code blocks make to Mathlib's documentation point to
  the Mathlib page when the declaration has one.
- A statement box of a Mathlib-credited page links the credited name to its
  page, and every statement box lists the Mathlib declarations its statement and
  proof use, up to 40 of each.
- The home page links to the Mathlib pages, and the search index gets one entry
  per Mathlib page.

The build reads ATLAS only from the built website, through its catalog
`dependencies/index.json`, never from `blueprint/`: a page the website does not
publish is never named, credited or counted. `check` requires each changed ATLAS
page to restore to its original bytes, and every link the Mathlib pages hold or
the build adds to lead to an existing file and anchor.

## Moved index pages

Module pages and their anchors never move. Index pages move when the taxonomy
changes: the root (route `""`), a scope's group page when the scope has a
module, at its scope path, and a topic's page when the topic has two or more
modules, at `<to>/<slugify(title)>`. A route is local to `mathlib/`, and
`outside` is never one. The record in `scripts/mathlib-moves.d/` says where some
index pages went, and the full website keeps a notice at each recorded route
that no page holds. A move without a row gets no notice.

### The record

Each change adds one fragment, `<YYYYMMDDTHHMMSSZ>-<slug>.jsonl`, named and read
like the card move ledger's ([cards.md](cards.md#move-ledger)): a published
fragment is never edited, renamed or deleted, no path is used twice, even after
a removal, and a new fragment's stamp is at most an hour past the check's clock.
Each line is one row:

```json
{"index": "Topology/old-topic", "existed_at": "<40-hex commit of main>", "kind": "topic", "title": "Old topic", "modules": ["Mathlib.A", "Mathlib.B"], "to": "Topology/new-topic"}
```

- `index`: `""` or one or more components, as many as the taxonomy's subfields
  nest plus one for a topic below them: the first matches `[A-Z][A-Za-z0-9]*`,
  the others `[a-z0-9]+(-[a-z0-9]+)*`.
- `existed_at`: a full commit of `main`'s first-parent chain, at or after the
  commit that added these pages, where the route existed. `kind` (`topic` or
  `group`), `title` (at most 200 characters) and `modules` (sorted) describe its
  owner in that commit's plan.
- `to`: the route it went to, or a module (`Mathlib.M`) whose page stands for
  it; it shares a module with `modules`.

Authors write rows and reviewers check them. This proposes a row, with a target
traced by its modules, for each index route of the base that the checkout lacks:

```sh
python scripts/build_mathlib_pages.py moves --base origin/main --graph mathlib-graph
```

`--at <commit>` proposes across one commit of `main`, `--write <slug>` puts the
rows in a new fragment, and `--modules <list>` reads the graph's modules from a
file, one a line, instead of a `mathlib-graph` artifact. Proposals are advice.

A recorded route is never a topic's again. A topic whose natural folder a folder
of its scope, a recorded route or an earlier topic has takes the next free `-2`,
`-3`, …. Of several rows for one group route, the one whose `existed_at` is
latest on `main`'s first-parent chain wins.

### Judging rows

A row is judged where it is introduced, on a pull request at its head or on
`main` at the commit that first had its path, against the rows accepted before
it. A pull request's new rows must pass; on `main` a failure is a warning and
the row is not honoured. A row passes when:

1. `existed_at` is on `main`'s first-parent chain, before the judging commit;
2. the route is an index route of the plan of `existed_at`, and the row's kind,
   title and modules are its owner's there;
3. the route is no index route of the judging commit's plan;
4. the target is live in that plan.

A target that shares no module with the row makes a plain notice. A refused row
reserves nothing. Judging recomputes plans on the run's graph, so a new row
whose commits have other universe inputs than the graph's is refused: the
`mathlib` entry of `lake-manifest.json`, `lean-toolchain`,
`scripts/dump_mathlib_dependencies.lean`, `scripts/extract_mathlib_graph.py` and
`scripts/extract_v2_lean_dependencies.py`. What cannot be read leaves the row,
and every row judged after it, unresolved, neither honoured nor refused.

A pull request that changes only the record does not build the website, so its
description carries the receipt of this command for its exact head, which
reviewers check against the pull request and the CI artifact:

```sh
python scripts/build_mathlib_pages.py check-moves --base <base> --graph <graph>
```

`check-moves` judges the head commit's tree, not the working tree. `--graph` is
a `mathlib-graph` artifact, a directory or the ZIP CI serves, made at the head
or at a commit of `main`'s first-parent chain with the head's universe inputs.
It exits 0 when every new row passes; 1 when a new row is refused or the change
has another error; 4 ("not certified") when it cannot read what it needs, such
as `main`'s record or history: run it again where the whole history can be read;
and 3 with `--modules`, whose receipt is advisory. In CI the graph is the run's
own artifact, and a shallow checkout fetches what it lacks from `origin`.

### Notices

From a route's honoured row, the build follows the targets through their own
rows to a live index or module page. An automatic notice ("This page moved",
"This section moved" for a group) redirects there by script, with a refresh for
readers without JavaScript and the page as canonical. A plain notice ("This page
was reorganised") has the link alone: it is used when the target shares no
module with what the route held, and for a chain that goes round, is ambiguous
or cannot be verified. A chain with no live end leads to the nearest live
enclosing index, with a warning. Notices are left out of the search index, the
navigation and the counts; in the GitHub Pages copy they redirect only with
JavaScript.

`build` writes the notices and reports each row's outcome under `moves`; `check`
requires a notice exactly as each honoured row gives it, and no other. On a pull
request, `check` fails on a new row that does not pass or a record it cannot
establish (exit 4); either fails only the Mathlib pages job. The record never
fails `build`.

## Building

After the website and the layer are built:

```sh
python -m unittest scripts.test_build_mathlib_pages
python scripts/build_mathlib_pages.py build site mathlib-graph site-full
python scripts/build_mathlib_pages.py check site mathlib-graph site-full
```

`build` needs the website's MkDocs environment and refuses a layer of another
ATLAS revision than the website's. The workflow's `build the Mathlib pages` job
runs the tests, builds and checks the full website (keeping `main`'s for three
days as `blueprint-site-full`), then packs and checks the GitHub Pages copy and
uploads it as a second Pages artifact, `github-pages-full`, once
`scripts/pages_size.sh` measures it at most 950 MB. [GitHub Actions and
publication](../infra/website.md#github-actions-and-publication) says when it is
published.
