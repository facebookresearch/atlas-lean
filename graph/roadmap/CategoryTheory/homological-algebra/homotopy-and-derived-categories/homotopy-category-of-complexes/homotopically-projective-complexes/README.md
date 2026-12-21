# Homotopically projective complexes

For an abelian category C, an integer-graded cochain complex K is K-projective if every cochain map from K to any acyclic cochain complex (one with zero homology in every degree) admits a homotopy to the zero map.

## Idea

An acyclic K-projective complex is contractible: its identity is one of the maps to which the defining condition applies.

## Statements

- [The K-projective condition](the-k-projective-condition.md) — `CochainComplex.IsKProjective`.

## In Mathlib

- [Maps out of a K-projective source after localization (`CochainComplex.IsKProjective.Qh_map_bijective`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/KProjective.lean#L43 "CochainComplex.IsKProjective.Qh_map_bijective")
