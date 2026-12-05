# Cofinal reindexing preserves infinity-categorical colimits

For a functor u:C→D of small infinity-categories, u is cofinal if and only if for every
diagram p:D→E, restriction induces an equivalence of cocone infinity-categories
E_(p/)→E_(pu/). Equivalently a cocone on p is a colimit precisely when its restriction
along u is a colimit. Taking opposites gives the corresponding limit-invariance
statement for coinitial functors.

## Proof sketch

The source identifies the cocone criterion with its right-fibration section test for
cofinality. The section comparison supplies the same universal mapping-space property
before and after reindexing; applying the criterion to the cone gives the colimit test.

## Depends on

- [Cofinal functor of infinity-categories](cofinal-functor.md)
- [Infinity-categories of cones and cocones](../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/cone-infinity-category.md)
- [Colimit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.1.1.8, all three equivalent conditions and proof.
