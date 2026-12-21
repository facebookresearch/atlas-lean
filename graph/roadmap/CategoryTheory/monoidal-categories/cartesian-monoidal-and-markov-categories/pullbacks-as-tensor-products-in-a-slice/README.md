# Pullbacks as tensor products in a slice

In a category with pullbacks, the slice over $X$ has a cartesian monoidal structure: its unit is the identity on $X$, and the tensor of $Y\to X$ and $Z\to X$ is their pullback with its map to $X$.

## Idea

A pair of maps over $X$ automatically agrees after composition to $X$. This is the compatibility required to induce a map into the pullback.

## Statements

- [Pullbacks as tensor products in a slice](statement.md) (`CategoryTheory.Over.cartesianMonoidalCategory`)

## In Mathlib

- The variant for chosen pullbacks uses those choices to compute the slice product: [`CategoryTheory.ChosenPullbacksAlong.cartesianMonoidalCategoryOver`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LocallyCartesianClosed/Over.lean#L87 "CategoryTheory.ChosenPullbacksAlong.cartesianMonoidalCategoryOver").
