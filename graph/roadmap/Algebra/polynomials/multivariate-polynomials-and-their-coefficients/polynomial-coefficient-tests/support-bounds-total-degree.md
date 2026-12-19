# A supported monomial gives a lower bound on total degree

Let $R$ be a commutative semiring with identity and let $P\in R[X_i:i\in I]$, where $I$ is any set. Suppose the finitely supported exponent vector $m:I\to\mathbb N$ belongs to the support of $P$, meaning that the coefficient of $X^m$ is nonzero. Then

$$
\sum_{i\in\operatorname{supp}(m)}m(i)\leq\deg P,
$$

where $\deg P$ is the total degree and the sum over an empty support is zero.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.le_totalDegree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L441 "MvPolynomial.le_totalDegree").
