# Cartesian marked models are simplicial for the sharp enrichment

The Cartesian model on marked simplicial sets over S is a simplicial model category with
mapping objects Map^sharp_S and tensor K^sharp×X over S. With S a point this is the
combinatorial simplicial marked model used as the value category for the projective
straightening diagram model.

## Proof sketch

The marked pushout-product theorem proves the simplicial cofibration condition. If the
simplicial-set input is a trivial Kan cofibration, mapping into a naturally marked
Cartesian fibrant target reduces to mapping into its maximal Kan core, which gives the
trivial-fibration condition. This proves compatibility for Map^sharp; the flat mapping
enrichment has different Joyal compatibility.

## Depends on

- [Cartesian model structure on marked simplicial sets over a base](marked-cartesian-model-structure.md)
- [Mapping simplicial sets between marked simplicial sets](../mapping-spaces-and-cores/marked-mapping-objects.md)
- [Simplicial model category](../quasi-categories-and-functors/simplicial-model-category.md)

## Proof depends on

- [Fibrant marked objects are precisely naturally marked Cartesian fibrations](../quasi-categories-and-functors/marked-cartesian-fibrant-object-criterion.md)
- [The maximal core of a quasi-category is Kan](../mapping-spaces-and-cores/quasi-category-core-is-kan.md)

## Expansion

- Retain the marked pushout-product/mapping-Kan lemmas from HTT3.1.2–3.1.4 as individual model-development support before declaring the full model route expanded.

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 3.1.4.4 and its complete pushout-product proof; Remark 3.1.4.5.
