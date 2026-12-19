# Representation by a universal element: definition

Let $F$ be a set-valued presheaf on $C$ and $x$ an element of $F(X)$. This element represents $F$ if for each object $Y$ the function from arrows $f:Y\to X$ to $F(Y)$ sending $f$ to the restriction of $x$ along $f$ is bijective.

Source: Mathlib, [`CategoryTheory.Functor.IsRepresentedBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/RepresentedBy.lean#L50 "CategoryTheory.Functor.IsRepresentedBy").
