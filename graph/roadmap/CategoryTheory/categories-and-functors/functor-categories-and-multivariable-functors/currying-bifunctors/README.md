# Currying bifunctors

For categories $C,D,E$ there is an equivalence between the category of functors from $C$ to the functor category $[D,E]$ and the category of functors from $C\times D$ to $E$. Uncurrying evaluates the first functor at the two successive inputs; currying fixes the first coordinate of a functor on the product.

## Idea

The two descriptions organise exactly the same dependence on two variables, including how natural transformations vary in both.

## Statements

- [Currying bifunctors: definition](statement.md) (`CategoryTheory.Functor.currying`)

## In Mathlib

- [Curry or uncurry functors in three variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/CurryingThree.lean#L32 "CategoryTheory.Functor.currying₃")
- [Curry or uncurry functors in four variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/CurryingFour.lean#L35 "CategoryTheory.Functor.currying₄")
