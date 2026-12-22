# Fractions for morphisms in the derived category

Let C be abelian with a chosen derived category and localization functor Q from integer-graded cochain complexes. For any two such complexes X,Y and any morphism f:Q(X) → Q(Y), there are a complex T and maps s:T → X and g:T → Y such that Q(s) is invertible and f = Q(g) ∘ Q(s)⁻¹.

## Idea

A single roof replaces a more general zigzag. The backwards arrow of the roof need only be invertible after localization, not an isomorphism of complexes.

## Statements

- [A roof with a common source](a-roof-with-a-common-source.md) — `DerivedCategory.right_fac`.
- [A roof with a common target](a-roof-with-a-common-target.md) — `DerivedCategory.left_fac`. This is the dual roof presentation: its denominator starts at the target rather than ending at the source.

## In Mathlib

- [Which maps become invertible under localization (`HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Localization.lean#L68 "HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso")
