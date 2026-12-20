# Homotopically injective complexes

For an abelian category C, an integer-graded cochain complex L is K-injective if every cochain map from any acyclic cochain complex (one with zero homology in every degree) to L admits a homotopy to the zero map.

## Idea

For instance, a complex which is both acyclic and K-injective is contractible: apply the condition to its own identity map.

## Statements

- [The K-injective condition](the-k-injective-condition.md) — `CochainComplex.IsKInjective`.

## In Mathlib

- [Maps into a K-injective target after localization (`CochainComplex.IsKInjective.Qh_map_bijective`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/KInjective.lean#L41 "CochainComplex.IsKInjective.Qh_map_bijective")
