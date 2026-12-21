# Split coequalizer diagrams

For f,g:X → Y and p:Y → Z, a split coequalizer structure consists of maps r:Z → Y and s:Y → X satisfying p ∘ f = p ∘ g, p ∘ r = id on Z, g ∘ s = id on Y, and f ∘ s = r ∘ p.

## Idea

The two sections witness how the diagram splits. Because the conditions are equations in identities and composition, applying a functor keeps the splitting data intact.

## Statements

- [Splitting data for a coequalizer](splitting-data-for-a-coequalizer.md) — `CategoryTheory.IsSplitCoequalizer`.

## In Mathlib

- [The dual splitting data for an equalizer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/SplitEqualizer.lean#L64 "CategoryTheory.IsSplitEqualizer")
