# Filtered colimits and small limits of spaces

For an infinite regular cardinal κ and a U-small κ-filtered infinity-category I,
colim_I:Fun(I,Spc_U)→Spc_U preserves κ-small limits.

## Proof sketch

Use the cofinal filtered-poset model for I. Rectify to a projective diagram of Kan
complexes. Filtered colimits of Kan complexes are Kan, and the colimit is also the
derived colimit. In each simplicial degree, κ-filtered colimits of sets commute with
products of fewer than κ factors and finite pullbacks. Kan fibration replacements
compute homotopy pullbacks and products, and the same finite-horn factorization
preserves them under the colimit. This proves the homotopy product/pullback comparison
and hence the κ-small limit comparison.

## Depends on

- [Kappa-filtered infinity-category](../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)

## Proof depends on

- [A cofinal filtered-poset model](../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/filtered-poset-cofinal-model.md)
- [Colimits in functor infinity-categories are pointwise](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.3.3, forward implication and projective Kan-model proof, pp390–391.
