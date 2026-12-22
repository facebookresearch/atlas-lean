# Aisles, coaisles and t-structures

On a pretriangulated category, a t-structure specifies isomorphism-closed classes Lₙ and Uₙ for each integer n. For any integer a, shifting by a takes members of Lₙ into Lₙ₋ₐ and members of Uₙ into Uₙ₋ₐ. One has L₀ ⊆ L₁ and U₁ ⊆ U₀, and every arrow from an object of L₀ to an object of U₁ is zero. For each object A there is a distinguished triangle X → A → Y → X[1] with X in L₀ and Y in U₁.

## Idea

For the standard t-structure on a derived category, a cutoff separates a complex into two truncations. The triangle records how the original complex is recovered from the two parts, not necessarily as their direct sum.

## Statements

- [The data and axioms of a t-structure](the-data-and-axioms-of-a-t-structure.md) — `CategoryTheory.Triangulated.TStructure`.

## In Mathlib

- [Induced t-structures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/TStructure/Induced.lean#L38 "CategoryTheory.ObjectProperty.HasInducedTStructure")
