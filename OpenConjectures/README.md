# OpenConjectures

Open-conjecture statements, their proved helpers, and recorded results and
counterexamples. An unproved claim is a definition of `Prop`, not an axiom, a
theorem with `sorry`, or a `theorem_wanted`. Importing a statement does not
assume it is true; `Results/` modules may supply proofs of particular variants
or their negations.

This library may import `MathlibExt`, `CSLibExt`, `PhyslibExt`, and `Domains`.
Those libraries and `WantedExt` must not import it. Every module follows ATLAS's
usual axiom, safety, and proof-hole checks. Tests belong in `OpenConjecturesTest`.

## Imported statements

- [`ConstantRoundLCLTreeDecidability`](ComputerScience/ConstantRoundLCLTreeDecidability/Statement.lean):
  effective decidability of constant-round deterministic LOCAL solvability on
  bounded-degree unrooted trees. The model uses radius views; equivalence with
  operational message-passing semantics is not proved here.
- [`GeneralizedStarHeightDecidability`](ComputerScience/GeneralizedStarHeightDecidability/Statement.lean):
  existence of a computable decider for bounded generalized star height of a
  regular language, with injective encodings of its input.
- [`BookRamseyNumbers`](GraphTheory/BookRamseyNumbers/Statement.lean):
  a computable family of graphs avoiding the two specified triangular books.
  The [binary-encoding helper](GraphTheory/BookRamseyNumbers/Helper/BinaryEncoding.lean)
  proves ASCII encoding/decoding round trips and equivalence of the encoded
  conjecture. It does not construct the graph family or establish a runtime bound.

## Source and license information

See [SOURCES.md](SOURCES.md) and the
[per-file manifest](../provenance/open-conjectures.json) for the 548 imported
Lean files, immutable sources, and retained copyright/license notices. The
selected code has Apache-2.0 or MIT upstream terms. Unresolved source-provenance
and source-text cases, and dependencies outside that selected set, are excluded.
A dependency's license does not establish the license of code that imports it.

The collection includes 537 upstream-derived statement modules, four result
modules, and three additional helper files, besides the three entries outlined
above. The statement modules retain their historical adequacy labels:
368 `needs_review`, 40 `partial_scope`, and 129 `source_faithful`.
Some recorded propositions are resolved or disproved; their presence does not
assert a current open status. This import checks code fidelity and compilation,
not the statements' equivalence to their mathematical sources. No label is
promoted. The Erdős Problem 450 helper is included on its own; its source
statement remains excluded.

Original notices are preserved or restored beneath the Meta integration header.
Source archives, raw problem prompts, reviews, and execution evidence are not
included. References inside original comments to upstream audit or registry
files refer to that project, not to files distributed here.
