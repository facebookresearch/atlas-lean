# The diagonal of a Lie basis matrix is two

Let $L$ be a Lie algebra over a commutative ring and $H$ a Lie subalgebra. Take Lie basis data for $H$ indexed by a finite set $I$: a nondegenerate integer matrix $A$ and triples $(h_i,e_i,f_i)$ in $L$. The $h_i$ are independent, commute and generate $H$ as a Lie algebra; the $e_i,f_i$ generate $L$. Within a triple, $h_i\ne0$, $[e_i,f_i]=h_i$, $[h_i,e_i]=2e_i$ and $[h_i,f_i]=-2f_i$. The remaining bracket rules are $[h_j,e_i]=A_{ij}e_i$, $[h_j,f_i]=-A_{ij}f_i$, and $[e_i,f_j]=0$ for $i\ne j$. Assume multiplication by each positive integer is injective on the additive group of $L$. Then $A_{ii}=2$ as an integer for every $i\in I$.

## Idea

The bracket $[h_i,e_i]$ has two descriptions, one from its triple and one from the matrix. Subtracting gives $(A_{ii}-2)e_i=0$. Since $[e_i,f_i]\ne0$, the vector $e_i$ is nonzero, and the injectivity assumption rules out a nonzero integer annihilating it. No division operation on $L$ is needed.

Source: Mathlib, [`LieAlgebra.Basis.A_diag_eq_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basis/Basic.lean#L78 "LieAlgebra.Basis.A_diag_eq_two").

## Statements

- [The diagonal of a Lie basis matrix is two](statement.md)
- [The root-system base recovers the Lie basis matrix](the-root-system-base-recovers-the-lie-basis-matr.md) — This identifies the entire matrix in the root-system indexing, not just its diagonal.
- [The Lie algebra equivalence from matching basis matrices](the-lie-algebra-equivalence-from-matching-basis.md) — This shows how matching all the matrix entries can identify two simple Lie algebras.

## In Mathlib

- [`LieAlgebra.Basis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basis/Basic.lean#L51 "LieAlgebra.Basis") — the complete basis data.
