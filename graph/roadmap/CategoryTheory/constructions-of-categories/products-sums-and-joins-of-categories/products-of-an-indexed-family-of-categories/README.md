# Products of an indexed family of categories

The product category of a family $(C_i)$ has objects that select one object of each $C_i$. A morphism is a family of component morphisms, and identities and composition are calculated at every index separately.

## Idea

The indices do not interact. A graded object is the special case where the category at every index is the same.

## Statements

- [Products of an indexed family of categories: definition](statement.md) (`CategoryTheory.pi`)

## In Mathlib

- [The binary product category uses pairs of arrows and componentwise composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Products/Basic.lean#L109 "CategoryTheory.prod'")
