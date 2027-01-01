# A supported monomial gives a lower bound on degree in one variable

Let $R$ be a commutative semiring with identity and let $P\in R[X_i:i\in I]$, where $I$ is any set. Suppose the finitely supported exponent vector $m:I\to\mathbb N$ belongs to the support of $P$, meaning that the coefficient of $X^m$ is nonzero. For each $i\in I$,

$$
m(i)\leq\deg_{X_i}P,
$$

where the right side is the degree in $X_i$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.monomial_le_degreeOf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L268 "MvPolynomial.monomial_le_degreeOf").
