# Simplicial model category

A simplicial model category is a model category A enriched, tensored, and cotensored
over simplicial sets, whose tensor functor A × sSet → A is a left Quillen bifunctor.
Equivalently, for a cofibration a → b and a fibration x → y, the induced simplicial
mapping comparison Map_A(b,x) → Map_A(a,x) ×_{Map_A(a,y)} Map_A(b,y) is a Kan fibration,
trivial when either given map is a weak equivalence.

## Depends on

- [Simplicial category](../coherent-nerve-and-enrichment/simplicial-category.md)
- [Kan complex](../../kan-complex.md)
- [Starting points for model-category theory](../../../../homotopical-algebra/model-category-development/foundations.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition A.3.1.5 and Remark A.3.1.6.
