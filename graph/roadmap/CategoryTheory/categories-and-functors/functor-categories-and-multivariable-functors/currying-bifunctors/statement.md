# Currying bifunctors: definition

For categories $C,D,E$ there is an equivalence between the category of functors from $C$ to the functor category $[D,E]$ and the category of functors from $C\times D$ to $E$. Uncurrying evaluates the first functor at the two successive inputs; currying fixes the first coordinate of a functor on the product.

Source: Mathlib, [`CategoryTheory.Functor.currying`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Currying.lean#L91 "CategoryTheory.Functor.currying").
