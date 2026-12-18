# Preservation of equalizers via comparison

Let f,g:X → Y be parallel arrows and G:C → D a functor. If both their equalizer and the equalizer of G(f),G(g) exist, and G preserves the limit of this parallel pair, then G applied to the first equalizer is canonically isomorphic to the second.

## Idea

The arrow being tested is fixed by its composite with the equalizer inclusion. Limit preservation supplies the inverse through the same universal property.

## Statements

- [Comparing a mapped equalizer with an equalizer](comparing-a-mapped-equalizer-with-an-equalizer.md) — `CategoryTheory.Limits.PreservesEqualizer.iso`.

## In Mathlib

- [Preservation of a limiting multifork — `CategoryTheory.Limits.Multifork.isLimitMapOfPreserves`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Multiequalizer.lean#L81 "CategoryTheory.Limits.Multifork.isLimitMapOfPreserves")
