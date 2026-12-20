# Pointwise monoidal structure on diagrams

For $C$ a category and $D$ monoidal, the category of functors $C\to D$ is monoidal by pointwise tensor. Its unit is constant at the tensor unit; the maps, associator, and unitors of the tensor are computed at each object of $C$.

## Idea

Equality between natural transformations can be checked component by component. The pentagon for diagrams therefore reduces at each object to the pentagon already known in $D$.

## Statements

- [Pointwise monoidal structure on diagrams](statement.md) (`CategoryTheory.Monoidal.functorCategoryMonoidal`)

## In Mathlib

- The coordinatewise structure for a family of possibly different monoidal categories: [`CategoryTheory.Pi.monoidalCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Pi/Monoidal.lean#L80 "CategoryTheory.Pi.monoidalCategory").
- [For diagrams of fixed small shape with limits, the limit functor is lax monoidal for the pointwise tensor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Limits/Basic.lean#L41 "CategoryTheory.Limits.instLaxMonoidalFunctorLim").
