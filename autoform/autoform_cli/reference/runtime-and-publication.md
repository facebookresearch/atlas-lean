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

`autoform render` writes [the graph's data](site.md#files-render-writes) from one read of the
blueprint and one of the Lean sources, so the same inputs and Autoform give the same files.

Render leaves out hidden files and folders. A `.autoform` folder fails the render
rather than leak, as do symbolic links, credentials, logs, provider state, and
agent and task state outside the folders it leaves out. Render also refuses an
output folder that overlaps the blueprint, and paths that differ only in case or
Unicode form from each other.

Every render writes `publication.json`, `autoform-publication/v3`, which holds no
timestamp or absolute path:

- `source_revision` and `lean_source_revision`: hashes of the blueprint and of
  the Lean sources, the latter empty when none is read;
- `git_ref`: the commit that holds the Lean sources render read, if one does;
- `nodes` and `dependencies`: their counts;
- `coverage`: the [coverage table](blueprint-format.md#coverage)'s counts, hash
  and `complete`;
- `files`: the hash of each file in the output;
- `autoform`: the `version`, `commit` and `source` of the Autoform that ran, best
  effort.

`git_ref` is set only when the project has a repository on the web and the Lean bytes
match a Git commit available locally, which it names by its full ID. Otherwise it is null,
and render warns with the first mismatch. The blueprint need not match, but if render
reads no Lean file, the blueprint alone decides.

Render replaces only an empty folder or a complete `autoform-publication/v2` or
v3 output whose files still match its `publication.json`. It builds the new one in a
hidden `.autoform-publication-*` folder beside the output and swaps it in whole,
so a failed render changes nothing. A killed one may leave that folder behind.
It can hold the previous output, so look before deleting it.
