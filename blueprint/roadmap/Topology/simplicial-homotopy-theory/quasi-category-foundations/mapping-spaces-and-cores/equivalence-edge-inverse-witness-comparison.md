# Equivalence edges are exactly edges with inverse simplices

For a quasi-category C and an edge f:x → y, f is an isomorphism in hC if and only if
there is an edge g:y → x and 2-simplices exhibiting gf as the degenerate identity at x
and fg as the degenerate identity at y. Thus the literal inverse-witness predicate and
the homotopy-category equivalence predicate agree on quasi-categories.

## Proof sketch

The homotopy category of a quasi-category has edge representatives and homotopies
represented by 2-simplices. An inverse in that category can be represented by an edge,
and the composition and homotopy criteria supply the two inverse triangles. Conversely,
those triangles impose the two inverse equations in hC.

## Depends on

- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [Is Equivalence](../../../not-yet-classified/edge-equivalence/is-equivalence.md)
- [The homotopy category of a simplicial set](../quasi-categories-and-functors/homotopy-category.md)

## Proof depends on

- [The homotopy category of a quasi-category is its edge category](../quasi-categories-and-functors/quasi-category-edge-homotopy-category-comparison.md)
- [Every edge-category morphism is represented by an edge](../quasi-categories-and-functors/edge-homotopy-categories/edge-homotopy-category-edge-representatives.md)
- [Equality of edge classes is parallel-edge homotopy](../quasi-categories-and-functors/edge-homotopy-categories/edge-class-equality-criterion.md)
- [A factorization of edge classes supplies a triangle](../quasi-categories-and-functors/edge-homotopy-categories/triangle-from-edge-class-factorization.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [checked edition](https://emilyriehl.github.io/files/elements.pdf), Lemma 1.1.12 and Definition 1.1.13.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 1.2.3.9 and §1.2.4.

## Expansion

Supply the quasi-category edge-homotopy relation, its composition/category construction and its identification with the path/triangle homotopy category: HTT Propositions 1.2.3.5, 1.2.3.7, 1.2.3.8 and 1.2.3.9. These results justify choosing a single-edge representative for an inverse and converting its two inverse equations to the displayed triangles.

The general simplicial-set homotopy-category constructor supplies path/triangle relations; it does not itself establish the quasi-category edge-class comparison. Retain the equivalence-edge predicate and both inverse-triangle witnesses.
