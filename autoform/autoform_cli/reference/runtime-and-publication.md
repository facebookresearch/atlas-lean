# Autoform runtime and publication

## Runtime contract

`autoform_cli.runtime` gives Python code a read-only, in-memory copy of the graph,
`autoform-runtime/v6`, with the fields of its `RuntimeGraph` and `RuntimeNode`. Autoform
builds it from the articles and their [annotations](links.md), and never writes or
trusts a `graph.json`. The copy leaves out operational state, a source target that is
neither an http(s) link nor a path inside the blueprint, and a `mathlib_file` that is
not a portable relative path.

Building it fails with `the article changed after the graph was loaded` when an
article's bytes are no longer the ones loaded. Durable records must name an
article by its `article_id`; only a temporary claim may fall back to its `id`,
which changes when it moves.

## Publication contract

`autoform render` writes the site source, a derived copy of the blueprint, from one read
of it and one of the Lean sources, so the same inputs and Autoform give the same files.

Render leaves out hidden files and folders. A `.autoform` folder fails the render
rather than leak, as do symbolic links, credentials, logs, provider state, and
agent and task state outside the folders it leaves out. Render also refuses an
output folder that overlaps the blueprint, and paths that differ only in case or
Unicode form from each other or from
[a file it writes](site.md#files-render-writes).

Every render writes `publication.json`, `autoform-publication/v3`, which holds no
timestamp or absolute path:

- `source_revision` and `lean_source_revision`: hashes of the blueprint and of
  the Lean sources, the latter empty when none is read;
- `git_ref`: the commit its repository links name, if any;
- `nodes` and `dependencies`: their counts;
- `coverage`: the [coverage table](blueprint-format.md#coverage)'s counts, hash
  and `complete`;
- `files`: the hash of each file in the site;
- `views`: the available views;
- `autoform`: the `version`, `commit` and `source` of the Autoform that ran, best
  effort;
- `inventory`: where each blueprint path went, to a site URL (`published`), a
  repository URL (`linked`) or a reason (`omitted`), with a left-out folder as
  one key. Its `basis` is `commit` over the verified commit's files, or
  `capture` over those render read.

Repository links appear only when the Lean bytes match a Git commit available
locally, which they name by its full ID. Otherwise the site has none, and render
warns with the first mismatch. Links to blueprint files also need the blueprint
to match that commit. If render reads no Lean file, the blueprint alone decides.

Render replaces only an empty folder or a complete `autoform-publication/v2` or
v3 site whose files still match its `publication.json`. It builds the site in a
hidden `.autoform-publication-*` folder beside the output and swaps it in whole,
so a failed render changes nothing. A killed one may leave that folder behind.
It can hold the previous site, so look before deleting it.
