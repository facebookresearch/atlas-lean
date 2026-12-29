# Autoform search

## Search contract

Use `autoform search` to find what the blueprint already has. It reads the Markdown afresh each
time, writes nothing, keeps no index and starts no process. An article is a hit only when every
query term is a substring of one of these fields, not necessarily the same one. Best first:

- `title`, without its markup;
- `lean`: each `lean` and `mathlib_declaration` name after its last dot; a term
  also matches as the whole name or its last components;
- `node_id`: the last component of the article's ID;
- `statement_text`: the statement as the site publishes it, with inline code and
  the content of formulas;
- `ancestors`: the titles of the articles that contain it, below the root;
- `qualified_names`: the ID and Lean names in full, so a namespace alone matches.

Other sections and facts are not searched. There is no phrase, synonym or prefix search, and
one absent term means no hit: `map` matches `roadmap`, but `unambiguous` does not match
`non-ambiguous`. Case, accents and typographic quotes and dashes do not matter. Common
endings are cut from the query alone, so `indices` does not find `index`; a term with a dot,
underscore or digit is kept whole. `S^1` does not find `S¹`, which reads as `S1`.

This rule, the JSON and the exit codes are the contract. How terms are cut and
ranked may change, and so may the text output.

Without `--library`, `--json` writes `autoform-search/v1`: `schema`, `source_revision`,
`open_statements`, `query`, `terms` (as searched), `filters` (always
`{"declaration":[],"state":[]}`), `limit`, `total_matches` (before `limit` applies) and
`hits`. A hit has:

- `node_id`, `article_path`, `article_revision`, `title`, and `shared_title`,
  true when another article has the same title;
- what the article records, null when it does not: `article_id`, `declaration`,
  `catalog`, `statement`, `proof`, `origin`, `review_approved`, `discussion`,
  `area` (not one `atlas.json` assigns), `navigation` and `mathlib_file`;
- `not_ready` and `mathlib`, false when it does not record them, and
  `mathlib_declarations`, then an empty list;
- `state`, derived, and `statement_text`, the authored Markdown;
- `source_targets`: its http(s) links and paths inside the blueprint;
- `lean_targets`, each a `declaration`, `source_file` (relative to `--lean-root`)
  and `line`, the last two null without `--lean-root` or when the name does not
  [resolve](validation-and-audit.md#the-lean-index);
- `used_by`, the first ten dependents by ID, and `used_by_count`, all of them;
- `matched_fields`, best first.

Search refuses, with exit 2, an article that changed while it ran.

### Searching a library the project depends on

`--library NAME`, repeatable, also searches the index a locked Lake package
publishes: `autoform-library-index.jsonl` at its root, or the file given as
`NAME=PATH`. It needs `--lean-root` naming the Lake project. The index format,
`autoform-library-index/v0`, and a library hit's fields may change without
notice until `v1`. Without `--library`, a note on stderr names the locked
packages that have an index.

Search reads an index only if the checkout is at its locked revision and has the
toolchain, direct dependencies and Lean files the index records. Otherwise it
leaves the library out and says why, on stderr and in `refused`. What it does
not check can be forged: the declaration records, the module headers, and the
index's `generator`, `probe` and `package`. Nor does it notice a package
replaced with `lake --packages=`.

A declaration matches when every term occurs in its last name component
(`lean`), docstring, module header (`module_doc`), full name or module
(`qualified_names`), the constants in its type (`mentions`) or its keyword
(`kind`), best first. `--limit` applies to each list.

With `--library` the JSON is `autoform-search/v2`: the v1 keys, `refused` (each
a `name` and `reason`) and `libraries`, each with `name`, `revision`,
`index_schema`, `generator`, `probe`, `total_matches`, `differences` and `hits`.

- `differences` lists the toolchain and direct dependencies whose locked
  revision is not the project's, as `what` (`lean_toolchain` or `dependency`),
  `name`, `library` and `project`, null where there is none. The library may
  still build.
- A hit has `name`, `kind`, `status` (`complete` or `wanted`), `module`,
  `source_file`, `line`, `signature`, `statement`, `docstring`, `mentions`,
  `auto_named`, `matched_fields`, `module_doc` (null unless it matched),
  `module_system` (`false` for a file a Lean module cannot import) and `import`,
  the line that makes it available, null for a `wanted` one, which has no proof.

### Citing declarations

`autoform check --lean-root` warns when an unproved article and a declaration in an
[indexed library](#searching-a-library-the-project-depends-on) cite the same arXiv paper or
DOI. It compares the declaration's docstring with the article's `## Sources` links and the
blueprint pages they name.

If the declaration applies, use it, and name it in full in the
[implementation note](blueprint-format.md#implementation-notes) of each article that does.
If not, name it in full on the source's page under `blueprint/sources/`, and say why.

Its full name in either place silences the warning. So does its last component
alone in project Lean, so a generic name such as `symm` can hide one.
Declarations that cite the source only in their module header share one warning,
which naming or importing the module silences. A bare number cites nothing.
