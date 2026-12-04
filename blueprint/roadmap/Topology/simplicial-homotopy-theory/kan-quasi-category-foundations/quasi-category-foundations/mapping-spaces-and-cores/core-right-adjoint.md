# The maximal core is right adjoint to groupoid inclusion

The inclusion of Kan complexes into quasi-categories has maximal core as a right
adjoint, as an ordinary functor and as a simplicially enriched functor after restricting
the quasi-category enrichment to invertible natural transformations. In particular this
core functor preserves ordinary limits and finite products.

## Proof sketch

A map from a Kan complex to a quasi-category sends every edge to an equivalence, so it
factors uniquely through the maximal core. In the enrichment by cores of functor objects
the same argument applies to every parameter simplex, establishing the enriched
adjunction. Limit preservation follows from the right-adjoint universal property.

## Depends on

- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [Kan complex](../../kan-complex.md)
- [Core](../../../../not-yet-classified/quasicategorical-models/core.md)
- [The maximal core of a quasi-category is Kan](quasi-category-core-is-kan.md)

## Proof depends on

- [Equivalence edges are exactly edges with inverse simplices](equivalence-edge-inverse-witness-comparison.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [checked edition](https://emilyriehl.github.io/files/elements.pdf), §12.1 following Lemma 12.1.9, Definitions 12.1.10–12.1.11 and Lemma 12.1.12.
