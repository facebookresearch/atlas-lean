# Essentially small categories

Fix a universe. A category is essentially small relative to it if it is equivalent to some category whose object type and all hom-types are small in that universe.

## Idea

The original collection of objects need not fit the universe; what matters is the existence of an equivalent small model.

## Statements

- [Essentially small categories: definition](statement.md) (`CategoryTheory.EssentiallySmall`)

## In Mathlib

- [Compare a category with its universe lift by an equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/ULift.lean#L67 "CategoryTheory.ULift.equivalence")
- [A universe inequality is equivalent to essential surjectivity of the universe-lift functor on types](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/UnivLE.lean#L37 "UnivLE_iff_essSurj")
