# Annotations in blueprint/links/

An article's checked [facts](blueprint-format.md#assertions-and-derived-status) go here, never
in frontmatter, as [literature-links](https://github.com/mathlib-initiative/literature-links)
1.0.2 annotations: one per `.json` file, or one a line in a `.jsonl` file. The `subject` names
the article, without a fragment. Each entry in `object` is an end, which takes a missing `type`
or `uri` from `links/roadmap/_defaults.json`. Where that holds
`{"object": {"type": "lean", "uri": "../../.."}}`, `links/roadmap/result.jsonl` may hold:

```json
{"subject":[{"type":"generic","uri":"../../roadmap/result.md"}],"id":"af_0123456789abcdef01234567","kind":"theorem","status":"formalized","object":[{"location":{"declaration":"Ns.main"},"role":"states"}],"extensions":{"org.autoform":{"origin":"cited"}}}
```

- `kind` is the `declaration`, and `id`, when it starts with `af_`, the `article_id`.
- Each `lean` end whose `uri` is the project, the blueprint's parent folder, gives a `lean`
  name. The one with `role` `states` takes the credit, or the only one if it has no role.
- A module catalog takes no credit, and needs none: its `status` covers every end.
- Otherwise `status` needs a credited end and no other Lean end with `role` `states`. `stated`
  is `statement: formalized`, `retracted` is `statement: retracted`, and `formalized` adds
  `proof: formalized` to the first, unless `kind` is `axiom` or a definition's.
- A `lean` end whose `uri` is `https://github.com/leanprover-community/mathlib4` gives a
  `mathlib_declaration` name and, from the first one's `module`, the `mathlib_file`.
- `extensions["org.autoform"]` holds `origin`, `discussion`, `review_approved`, `area`,
  `catalog` and `navigation`, and `not_ready` and `mathlib` as JSON booleans.

A fact that cannot be used is left out with a warning. One in frontmatter makes `render` fail.
