# Autoform work

What the `autoform work` reports contain: the frontier, an article's context and
the pages still to break down. The [CLI reference](../README.md#work) gives the
synopses and exit statuses.

## Work list and context

`work context` takes the path-derived node ID or an `article_id` and reports the
article, dependencies, source and Lean targets, blockers, article and graph
source revisions (the article revision hashes that article and its annotation
alone), and the claim target, which prefers the `article_id`. A Lean target's
`source_file` is always null; `search --lean-root` gives a Lean name's file and
line. Blockers are unmet dependency IDs or `roadmap:not-a-formalizable-leaf`,
`roadmap:missing-article-id`, `roadmap:missing-article-revision`, or
`roadmap:not-ready`. `work list` fails if an unfinished formalizable leaf lacks
an `article_id`; `work context` still selects such an article by path ID to
report the blocker. An article recording `statement: retracted` is a revision:
JSON `revision` is true, and the text adds a `revision:` (list) or `Revision:`
(context) line. Both commands are read-only and refuse an article whose bytes changed after the graph loaded;
rerun once the project is idle.

Under the open policy the text of `work list` starts with an `Open statements:
allowed` line and adds an `assumes:` line under each item resting on open
statements; `work context` prints `Open statements:` and `Assumes:` lines. JSON
uses `autoform-work/v2`: the frontier and every item carry `open_statements`,
and every item carries `assumes`, the open statements its proof rests on (empty
under the strict policy), and `revision`.

## Work nodes

`work nodes` lists the pages still to break down, in node-id order: each page
that is no container and whose derived state is `not_ready` (its annotation
marks it not ready and nothing states or proves it), as the site's search index
marks them. JSON uses `autoform-work-nodes/v1`: the graph `source_revision` and
`items`, each with `node_id`, `article_id`, `title` and `article_path`. It reads
the roadmap and its annotations only, so it needs no Lean build or rendered site.
