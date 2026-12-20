# Pullbacks of cospans

A pair of arrows f:X → Z and g:Y → Z has a pullback if its cospan admits a limit. This means there is an object P with maps to X and Y that agree after composition to Z, universal for pairs of maps from one object with that agreement.

## Idea

An arrow to the pullback encodes a pair of arrows that become equal at the common target. It is their agreement, rather than an arbitrary pair of coordinates, that distinguishes a pullback from a product.

## Statements

- [Existence of a pullback](existence-of-a-pullback.md) — `CategoryTheory.Limits.HasPullback`.

## In Mathlib

- [Pullbacks in an opposite category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Opposites/Pullbacks.lean#L32 "CategoryTheory.Limits.hasPullbacks_opposite")
- [Associativity of iterated pullbacks](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Assoc.lean#L142 "CategoryTheory.Limits.pullbackAssoc")
- [A choice of pullback data](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/ChosenPullback.lean#L32 "CategoryTheory.Limits.ChosenPullback")
- [Existence when one leg is invertible](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Iso.lean#L58 "CategoryTheory.Limits.hasPullback_of_left_iso")
- [Cones on a cospan](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/PullbackCone.lean#L88 "CategoryTheory.Limits.PullbackCone")
- [The three objects of the walking cospan](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Cospan.lean#L38 "CategoryTheory.Limits.WalkingCospan")
