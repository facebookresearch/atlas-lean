# Homology detects derived isomorphisms

In the chosen derived category of an abelian category, a morphism is an isomorphism if and only if it induces an isomorphism on homology in every integer degree.

## Idea

The cone measures the failure of a morphism to be invertible. When the map is an isomorphism on homology, the cone has zero homology and becomes zero in the derived category.

## Statements

- [The homology test for invertibility](the-homology-test-for-invertibility.md) — `DerivedCategory.isIso_iff`.

## In Mathlib

- [The homological functor in a single degree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory/HomologicalFunctor.lean#L34 "HomotopyCategory.instIsHomologicalIntUpHomologyFunctor")
