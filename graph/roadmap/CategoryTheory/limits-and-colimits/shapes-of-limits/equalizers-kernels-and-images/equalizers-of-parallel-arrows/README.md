# Equalizers of parallel arrows

A pair f,g:X → Y has an equalizer if the parallel-pair diagram has a limit. Equivalently there is an arrow e:E → X with f ∘ e = g ∘ e such that each h:T → X satisfying f ∘ h = g ∘ h factors uniquely through e.

## Idea

Equality of the two composites is what allows a map to factor through an equalizer. The wide version replaces the two arrows by an indexed family.

## Statements

- [Existence of an equalizer](existence-of-an-equalizer.md) — `CategoryTheory.Limits.HasEqualizer`.

## In Mathlib

- [Equalizers in the opposite category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Opposites/Equalizers.lean#L32 "CategoryTheory.Limits.hasEqualizers_opposite")
