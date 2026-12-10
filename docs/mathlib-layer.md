# The Mathlib layer of the graph

The graph also covers Mathlib at the pinned revision: one node per Mathlib
declaration a mathematician could cite, statement and proof edges between them
from compiled Lean, bridge edges from ATLAS's pages to the Mathlib nodes they
use, and each node's topic in `scripts/taxonomy.json`.
`scripts/website/dump_mathlib_dependencies.lean` reads the compiled constants and
`scripts/website/extract_mathlib_graph.py` builds the files below. The workflow's
`build the Mathlib layer` job uploads them as the `mathlib-graph` artifact, with
this page as `SCHEMA.md`, except the two dumps: the v2 dump is that job's
`v2-mathlib-dump` artifact, and the Mathlib dump is not kept as an artifact.
They are build outputs, never committed. [Mathlib pages](graph/mathlib-pages.md)
describes the pages built from the layer.

## Nodes

Every constant declared in a Mathlib module gets a dump row. A constant is a
node unless the first rule below that applies removes it; `graph-meta.json`
counts what each rule removes, with examples.

| Rule | Removes |
|---|---|
| `excluded_module` | constants of `Mathlib/Tactic`, `Mathlib/Lean`, `Mathlib/Util`, `Mathlib/Testing`, `Mathlib/Deprecated`, `Mathlib/Init.lean` and `Mathlib/Tactic.lean` |
| `private` | private names, including a `module` file's non-public declarations |
| `lean:internal` | names with a part that starts with `_` or is a number, and `eq_1`, `match_1`, `proof_1`, `omega_1` parts (`Name.isInternalDetail`) |
| `lean:recursor` | recursors (`T.rec`) |
| `lean:aux_recursor` | `casesOn`, `recOn`, `brecOn`, `below` and sparse `casesOn` |
| `lean:no_confusion` | `noConfusion` and `noConfusionType` |
| `lean:matcher` | matchers |
| `lean:reserved` | reserved names Lean realises on demand: `eq_def`, `induct`, `fun_cases`, `congr_simp`, ... |
| `constructor` | constructors: their types are part of their inductive type's statement |
| `generated` | constants with no declaration range, which commands and attributes generate (`ctorIdx`, `mk.injEq`, `mk.inj`, `sizeOf_spec`, `ctorElimType`) |
| `deprecated` | `@[deprecated]` declarations |
| `metaprogramming` | `meta` or `unsafe` constants (syntax, delaborators, tactic extensions); names under `Mathlib`, `Lean`, `Qq`, `Aesop`, `ProofWidgets` or `Plausible` (`Mathlib.Meta.NormNum.*`); types that use Lean's expressions, syntax, names, levels or elaboration monads, `Qq` or `ProofWidgets`; instances of a class under `Lean` (`Lean.Grind.CommRing`, `Lean.ToExpr`) or of `Repr`, `ToString`, `Std.ToFormat` or `Hashable` |
| `data_field` | the projection of a structure's own field that is not a proposition (`Norm.norm`, `Subgroup.carrier`): uses of it reach the structure through its type |

What remains are theorems, definitions, abbreviations, structures, classes,
inductive types, instances, the fields of structures and classes that state
axioms (`Semigroup.mul_assoc`), and parent projections (`Ring.toSemiring`,
`RingHom.toMonoidHom`). Instances and parent projections are nodes so that edges
stop at them instead of reaching the proofs inside them.

## Edges

Edges follow `scripts/graph/extract_v2_lean_dependencies.py`, by the kind Lean
compiles each constant to:

- A node's statement edges come from its type, and from its value when that
  value is part of what it states: the body of a definition, an abbreviation or
  an instance of a class of data, and an inductive type's constructors. Such
  nodes get no proof edges.
- A theorem's proof, an instance of a proposition's included, and an `opaque`
  body give proof edges, minus the statement ones.
- A use of a constant that is no node reaches the nodes behind it: through what
  it states (its type, and its body if it is a definition) for statement edges,
  through everything it uses for proof edges.
- Statement edges inside a group of nodes that reach each other (mutual
  inductive types or definitions) are left out and the group is listed, so the
  statement graph is acyclic; `graph-meta.json` records the check.
- Uses of constants outside Mathlib (Lean core, Batteries) are not recorded.

Bridge edges apply the same rules to ATLAS's pages (the Lean names that
`blueprint/links` annotations link, as Autoform reads them) over the v2 and
Mathlib constants together, and keep the edges whose target is a Mathlib node. A
declaration a row lists under `duplicates` counts as part of its page, as in the
v2 extraction. Uses of CSLib, Physlib and other libraries are not followed. With
`--check-v2`, as the workflow runs it, the same computation must give exactly
the pages and ATLAS-to-ATLAS edges of `build/lean-dependencies.json`.

## Topics

`join` resolves each node's module key (`Mathlib/Topology/Basic`) in the
`placements` of `scripts/taxonomy.json`: the module's own key, else its nearest
placed directory, as `generate_wiki.py` places ATLAS's modules. A key's value is
exactly `{"to": "Subject/field[/subfield...]", "title": "..."}` or
`{"exclude": "reason"}`; a top-level `mathlib_exclusions` map (`{key: reason}`)
excludes too, and its keys must be Mathlib keys. The bare key `Mathlib` belongs
to `Mathlib.lean` only and is never a fallback. A malformed value, or a key
placed twice differently or both placed and excluded, is an error. A node
without a placement is unplaced; exclusions annotate nodes and remove neither
nodes nor edges.

Placement targets must be fields or subfields of `--taxonomy` (default
`scripts/taxonomy.json`) or of the classification proposals' `new_fields` and
`new_subfields`. `join-report.json` lists every other target; with `--strict`,
as the workflow runs it, one fails the run. Unplaced nodes are reported and
never fail it.

## Files

All JSON lines files are gzipped and sorted; identical inputs give identical
uncompressed content.

`mathlib-dump.jsonl.gz`: one row per constant declared in a Mathlib module.

| Field | Meaning |
|---|---|
| `name`, `module` | the constant and its module (`Mathlib.Topology.Basic`) |
| `kind` | `theorem`, `def`, `axiom`, `opaque`, `inductive`, `constructor`, `recursor` or `quot` |
| `private`, `unsafe`, `meta` | the name is private; the constant is unsafe; it was declared `meta` |
| `aux` | Lean's reason to treat it as generated (`internal`, `recursor`, `aux_recursor`, `no_confusion`, `matcher`, `reserved`), or null |
| `instance`, `class`, `structure` | instance attribute; class; structure |
| `projection` | for a structure projection: `structure`, `field`, `subobject` (a parent's field) and `from_class` |
| `parent_projection` | for the projection to a parent named in the structure's `extends` (a subobject field, or the generated `toB` of a parent that shares fields with another), the structure; else null |
| `deprecated` | `{new, since}` for a deprecated constant, else null |
| `reducibility` | `reducible`, `semireducible`, `irreducible`, `instance_reducible` or `implicit_reducible` |
| `prop` | whether its type is a proposition (computed for possible nodes and projections; null otherwise or on failure) |
| `head` | the constant at the head of its type's conclusion (an instance's class) |
| `ctors`, `mutual` | an inductive type's constructors; the other constants of its mutual block |
| `doc`, `line`, `name_line` | docstring; first line of the declaration (its docstring included) and of its name, from the declaration range |
| `to_additive`, `to_dual` | the `to_additive` and `to_dual` translations of the name |
| `simp` | whether it is a `simp` lemma |
| `type_meta` | constants of Lean's metaprogramming namespaces that its type uses |
| `signature` | the pretty-printed signature, for possible nodes (not private, generated, deprecated, a constructor or a recursor) |
| `type`, `value` | the Mathlib constants its type and its value use (an inductive type's value: its constructors' types) |

`v2-mathlib-dump.jsonl.gz` has the same rows for the constants of the v2
modules, keeping uses of v2 and Mathlib constants. Each dump has a `*-meta.json`
with the Lean version, the package revisions, the ATLAS commit, the module and
row counts, and the run times.

`nodes.jsonl.gz`: one row per node.

| Field | Meaning |
|---|---|
| `name`, `module`, `key` | the declaration, its module, and the module's taxonomy key |
| `kind` | `theorem`, `definition`, `abbreviation`, `structure`, `class`, `inductive`, `instance`, `field`, `opaque` or `axiom` |
| `lean_kind` | the dump's `kind` |
| `line`, `name_line` | as in the dump |
| `doc`, `has_doc` | the docstring, and whether there is one |
| `signature` | the pretty-printed signature |
| `proposition` | whether it states a proposition |
| `simp` | whether it is a `simp` lemma |
| `additive`, `multiplicative`, `dual` | `to_additive` partners in each direction, and the `to_dual` partner |
| `instance_of` | an instance's class |
| `projection_of`, `parent_projection` | for a field or a parent projection, the structure it belongs to; `true` for a parent projection: the dump's `parent_projection`, or any subobject field (an embedded parent, an indirect parent's included) |

`edges.jsonl.gz`: one row per edge,
`{source, target, kind, part, direct, through}`. `kind` is `statement` or
`proof`; `part` is `type` for a statement edge its type gives, `value` for one
only its value gives and for every proof edge; `direct` says whether the source
uses the target itself; for an edge that only passes through hidden constants,
`through` lists the rules of the first hidden constants on its way (`private`,
`lean:internal`, `excluded_module`, `data_field`, ...).

`bridge-edges.jsonl.gz`: the same fields for edges from ATLAS pages to Mathlib
nodes, with `library` (`MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains` or
`WantedExt`); `through` may name `atlas_non_article`, an ATLAS constant no page
links.

`topics.jsonl.gz`: one row per node, `{name, key, placement}` with `to` and
`title` when placed or `exclude` when excluded; `placement` is the matching key,
null when unplaced.

`graph-meta.json`, `bridge-meta.json`, `join-report.json`: rule counts and
examples, mutual groups and cycle checks, edge counts by how they are produced,
the bridge's agreement with the v2 extraction; the join's inputs, its node and
module counts by placed, excluded and unplaced, the unplaced modules, the
placement keys that match no node, and the targets that name no field
(`targets_not_in_taxonomy`). `stats.json` summarises them: nodes by kind and
Mathlib directory, edges by kind, weak components, the most used nodes, ATLAS
pages with a bridge edge, topics, versions and run times.

## Building

The workflow's `build the Mathlib layer` job builds the layer beside
`build the wiki`, from the same builds and v2 extraction. A failure fails that
job alone; the website does not read the layer. The edges of the website's own
Mathlib-credited pages come from the `build the wiki` job's registry
([Mathlib-credited pages](graph/maintaining.md#mathlib-credited-pages)), not
from this layer. Runs other than pull requests cache the Mathlib dump and its
graph, which depend only on the pins and the scripts, in a `mathlib-graph-*`
cache. After the build and the v2 extraction ([Local environment and
tests](infra/website.md#local-environment-and-tests)):

```sh
python scripts/website/extract_mathlib_graph.py dump mathlib-graph/mathlib-dump.jsonl.gz
python scripts/website/extract_mathlib_graph.py dump --modules v2-modules.txt \
  --keep Mathlib,MathlibExt,CSLibExt,PhyslibExt,Domains,WantedExt \
  mathlib-graph/v2-mathlib-dump.jsonl.gz
python scripts/website/extract_mathlib_graph.py graph \
  mathlib-graph/mathlib-dump.jsonl.gz mathlib-graph
python scripts/website/extract_mathlib_graph.py bridge \
  mathlib-graph/v2-mathlib-dump.jsonl.gz mathlib-graph \
  --mathlib-dump mathlib-graph/mathlib-dump.jsonl.gz \
  --check-v2 build/lean-dependencies.json
python scripts/website/extract_mathlib_graph.py join --strict mathlib-graph
python scripts/website/extract_mathlib_graph.py stats mathlib-graph
```

`dump` runs in shards that each import every listed module and take about 9 GB
of memory, mostly shared `.olean` pages; `--jobs` sets how many run at once.
