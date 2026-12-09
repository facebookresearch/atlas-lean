# Cochain complexes

Let C be a category with zero morphisms and let I be an additive right-cancellative
semigroup with a distinguished element 1. An I-indexed cochain complex is a family
of objects Xⁱ with maps dⁱʲ: Xⁱ → Xʲ, where dⁱʲ = 0 unless j = i + 1, and every
composite dⁱʲ followed by dʲᵏ is zero. A morphism is a family of component maps
commuting with the differentials.

For I = ℤ this is the usual integer-graded cochain complex, with differential of degree +1.
For I = ℕ the same definition gives a nonnegative cochain complex. Mathlib represents
both as homological complexes with the upward successor shape.

The definition of a complex is separate from the choice of a resolution, comparison or
filtered total. Those constructions are organized by
[coherent derived comparisons](../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/coherent-derived-comparisons.md),
[higher extensions and truncation methods](../resolutions-and-derived-functors/higher-extensions-and-truncation-methods.md)
and [filtered convergence comparisons](../../CategoryTheory/homological-algebra/spectral-sequences/filtered-convergence-comparisons.md).

## Sources

- The mathlib Community, *mathlib4*, pinned revision
  [fc4f59e5](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean),
  `CochainComplex` and the upward complex shape.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press,
  1994, [book](https://doi.org/10.1017/CBO9781139644136), “Basic Definitions.”
