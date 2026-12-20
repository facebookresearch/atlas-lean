# One-object bicategories from monoidal categories

A monoidal category gives a bicategory with a single object. The 1-cells are its objects and the 2-cells are its arrows; the identity 1-cell is the tensor unit and horizontal composition is tensor product: following $X$ by $Y$ gives $X\otimes Y$, with no braiding assumed. Vertical composition, whiskering, associator and unitors are those of the monoidal category.

## Idea

With just one object every pair of 1-cells can be composed. This makes composition perform the role of a tensor product.

## Statements

- [One-object bicategories from monoidal categories: definition](statement.md) (`CategoryTheory.MonoidalSingleObj`)

## In Mathlib

- [Endomorphism 1-cells form a monoidal category under composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/End.lean#L27 "CategoryTheory.EndMonoidal")
