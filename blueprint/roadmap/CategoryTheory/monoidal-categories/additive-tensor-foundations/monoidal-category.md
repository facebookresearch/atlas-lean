# Monoidal categories with coherent tensor data

A monoidal structure on an ordinary category $\mathcal C$ consists of a tensor bifunctor $\otimes$, a unit object $\mathbf1$, and natural isomorphisms

$$
\alpha_{X,Y,Z}:(X\otimes Y)\otimes Z\longrightarrow X\otimes(Y\otimes Z),\quad
\lambda_X:\mathbf1\otimes X\longrightarrow X,\quad
\rho_X:X\otimes\mathbf1\longrightarrow X.
$$


Tensoring preserves identities and composition. The associators satisfy the pentagon equation and the unitors satisfy the triangle equation. The native datum presents the bifunctor using left and right whiskering and their compatibility with tensor products of morphisms; associativity is expressed by the displayed isomorphisms.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.MonoidalCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Category.lean), the named declaration and its defining fields or comparison construction.
