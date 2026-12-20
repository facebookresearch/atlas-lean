# Substitution in a bifunctor: definition

Given bifunctors $F:C_1\times C_2\to B$ and $G:B\times C_3\to D$ in curried form, substitution in the first argument of $G$ gives the trifunctor with value $G(F(x_1,x_2),x_3)$. It acts in the first two variables through $F$ and then $G$, and in the third directly through $G$.

Source: Mathlib, [`CategoryTheory.bifunctorComp₁₂`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Trifunctor.lean#L44 "CategoryTheory.bifunctorComp₁₂").
