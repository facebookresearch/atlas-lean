# Locally discrete bicategories

A bicategory is locally discrete if every hom-category is discrete: a 2-cell can exist only between equal 1-cells, and then there is just the identity after identifying the endpoints.

## Idea

This constrains 2-cells, not 1-cells. The ordinary category of 1-cells can still contain nonidentity arrows.

## Statements

- [Locally discrete bicategories: definition](statement.md) (`CategoryTheory.Bicategory.IsLocallyDiscrete`)

## In Mathlib

- [Promote an ordinary functor to a pseudofunctor between the locally discrete bicategories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Functor/LocallyDiscrete.lean#L113 "CategoryTheory.Functor.toPseudofunctor")
