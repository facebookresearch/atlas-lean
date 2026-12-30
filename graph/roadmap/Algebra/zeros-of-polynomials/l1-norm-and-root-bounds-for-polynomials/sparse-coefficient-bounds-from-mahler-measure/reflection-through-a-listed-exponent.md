# Coefficient reflection with a prescribed upper index

Let $R$ be a semiring with identity, not necessarily commutative. For $L\ge0$ an integer and $P=\sum_{r\ge0}a_r X^r\in R[X]$, define $\operatorname{ref}_L(P)$ by moving each term $a_r X^r$ to $a_r X^{\rho_L(r)}$, where

$$
\rho_L(r)=\begin{cases}L-r,&0\le r\le L,\\r,&r>L.\end{cases}
$$

Coefficients outside the finite support are zero. The index $L$ need not equal the degree, and terms above $L$ stay in place.

## Sources

- Mathlib: [Polynomial.reflect](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L88 "Polynomial.reflect").
- Mathlib: [Polynomial.coeff_reflect](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L96 "Polynomial.coeff_reflect") for the coefficient convention.
