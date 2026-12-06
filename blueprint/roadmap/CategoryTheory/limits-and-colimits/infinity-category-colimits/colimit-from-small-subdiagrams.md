# A colimit is a filtered colimit of its small subdiagrams

For an infinite regular κ in U, a U-small simplicial set K and p:K→C with C admitting U-small colimits, let I be the poset of κ-small simplicial subsets K_i⊆K. Then I is U-small and κ-filtered, and the canonical comparison colim_(i in I) colim_(K_i) p|K_i→colim_K p is an equivalence. Smallness of a simplicial subset counts its nondegenerate simplices.

## Proof sketch

The union of fewer than κ small subcomplexes is κ-small, so I is κ-filtered. Every simplex of K occurs in a nonempty filtered subposet of I. The source assembles the small colimit cocones into its diagram K_F; its simplex occurrence criterion makes the comparison cofinal and identifies that assembled colimit with the original one. This gives the stated filtered presentation.

## Depends on

- [Colimit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Kappa-filtered infinity-category](../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [Simplicial set](../../../Topology/simplicial-homotopy-theory/simplicial-set.md)

## Proof depends on

- [Cofinal reindexing preserves infinity-categorical colimits](../../adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)
- [Higher Quillen Theorem A](../../adjunctions-and-kan-extensions/infinity-kan-extensions/higher-quillen-theorem-a.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.2.3.4, Proposition 4.2.3.8, Remark 4.2.3.9 and Corollary 4.2.3.10; the small-subdiagram argument in Corollary 4.2.3.11.
