# A cofinal filtered-poset model

For an infinite regular cardinal κ in U, every U-small κ-filtered infinity-category I
admits a U-small κ-filtered partially ordered set A and a cofinal functor N(A)→I.

## Proof sketch

Replace I by I×N(X), where X is a U-small set of size at least κ made into the
indiscrete groupoid. Index its κ-small simplicial subsets with a final vertex by
inclusion. Every κ-small subset is contained in one of these: extend its projection to I
over a cone, and send the cone vertex to a fresh coordinate of X, making the extension
injective. This indexing poset is κ-filtered. The source final-vertex retraction of the
simplicial replacement gives a coherent functor from its nerve to I×N(X), and the
final-vertex gluing criterion makes it cofinal. Project to I.

## Depends on

- [Kappa-filtered infinity-category](kappa-filtered-infinity-category.md)
- [Cofinal functor of infinity-categories](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/cofinal-functor.md)

## Proof depends on

- [Cofinal reindexing preserves infinity-categorical colimits](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.1.16 and complete fresh-coordinate/final-vertex proof, pp382–383.
