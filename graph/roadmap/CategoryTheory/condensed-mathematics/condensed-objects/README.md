# Condensed objects

Fix a universe of test spaces and a target category $C$. The category of condensed objects in $C$ is the category of $C$-valued sheaves for the coherent Grothendieck topology on compact Hausdorff spaces in that universe. Morphisms are natural transformations of the underlying presheaves, with pointwise identities and composition.

## Idea

The argument of a condensed object is a compact test space, not just a point. The sheaf condition controls how sections over a space are recovered from sections over a cover.

## Statements

- [Condensed objects: definition](statement.md) (`Condensed`)

## In Mathlib

- [Comparison of the Stonean and compact Hausdorff sites (`equivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Equivalence.lean#L50 "Condensed.StoneanCompHaus.equivalence")
- [From a sheaf on compact Hausdorff spaces to a condensed object (`ofSheafCompHaus`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Explicit.lean#L108 "Condensed.ofSheafCompHaus")
