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

`--json` writes `autoform-search/v1`: `schema`, `source_revision`,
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
