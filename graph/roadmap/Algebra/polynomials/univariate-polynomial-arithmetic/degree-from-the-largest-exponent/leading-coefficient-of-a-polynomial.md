# Leading coefficient of a polynomial

Let $R$ be a semiring with identity, not necessarily commutative, and $P\in R[X]$. Write $d$ for the largest exponent with nonzero coefficient in $P$, with $d=0$ when $P=0$. The **leading coefficient** of $P$ is the coefficient of $X^d$ in $P$. In particular, the leading coefficient of the zero polynomial is zero.

## Sources

- Mathlib, [`Polynomial.leadingCoeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L55 "Polynomial.leadingCoeff").
