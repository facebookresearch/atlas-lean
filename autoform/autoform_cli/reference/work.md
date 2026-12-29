# Autoform work

`autoform work list` gives the results ready to state or prove, `work context` one article
and what blocks it, and [`work nodes`](#work-nodes) the pages still to break down. This page
explains their reports; the [CLI reference](../README.md#work) gives the commands.

## Work list and context

`autoform work list --json` writes `autoform-work/v2`: `schema`,
`source_revision`, `open_statements` and `items`. `autoform work context --json`
gives `schema`, `source_revision` and one `item`. An item has:

- `node_id`, `article_id`, `title`, `article_path`, and `claim_target`, its
  `article_id` if it has one, else its `node_id`;
- `article_revision`, a hash of the article and its annotation alone;
- `phase`, the next one (`statement`, `proof` or null), `ready` and `state`;
- `blockers`, always empty in `work list`: the prerequisites it waits for, or
  `roadmap:not-a-formalizable-leaf`, `roadmap:missing-article-id`,
  `roadmap:missing-article-revision` or `roadmap:not-ready`;
- `dependencies`, `source_targets` (in `work list`, only paths in the repository)
  and `lean_targets`, whose `source_file` is always null
  (`autoform search --lean-root` gives it);
- `open_statements`, the policy, and `assumes`, the open statements its proof rests on;
- `revision`, true when the article records `statement: retracted`.

`work list` fails, naming the article, if an unfinished formalizable leaf has no
[`article_id`](blueprint-format.md#assertions-and-derived-status). `work context` still
finds it by its [path-based `node_id`](blueprint-format.md). Both refuse an article that
changed while they ran.

## Work nodes

`autoform work nodes` lists the pages still to break down, sorted by ID: the leaves marked
`not_ready` that nothing states or proves yet. Its JSON, `autoform-work-nodes/v1`, has
`schema`, `source_revision` and `items`, each with `node_id`, `article_id`, `title` and
`article_path`. It needs no Lean build or rendered site.
