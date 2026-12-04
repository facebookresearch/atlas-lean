# The maximal core of a quasi-category is Kan

For a quasi-category C, the full simplicial subset C^≃ consisting of simplices whose
edges are equivalences is a Kan complex. It is the largest Kan subcomplex of C: every
simplicial map K → C from a Kan complex factors uniquely through C^≃.

## Proof sketch

The edge-defined subcomplex inherits inner-horn fillers. Its edges have inverses that
remain inside the same subcomplex, so the Kan/groupoidal criterion supplies outer-horn
fillers. A map from a Kan complex preserves equivalences, yielding its unique
factorization.

## Depends on

- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [Kan complex](../../kan-complex.md)
- [Core](../../../../not-yet-classified/quasicategorical-models/core.md)
- [Is Equivalence](../../../../not-yet-classified/edge-equivalence/is-equivalence.md)

## Proof depends on

- [A quasi-category is Kan exactly when every edge is an equivalence](../quasi-categories-and-functors/quasi-category-kan-iff-equivalences.md)
- [Equivalence edges are exactly edges with inverse simplices](equivalence-edge-inverse-witness-comparison.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 1.2.5.3, complete proof.
