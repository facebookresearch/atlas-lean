# The positive-degree coefficients in the next Hermite polynomial

In the probabilists’ Hermite polynomials over $\mathbb Z$, let $a_{n,j}$ denote the coefficient of $X^j$ in $\mathrm{He}_n$. For every $n,k\ge 0$,

$$a_{n+1,k+1}=a_{n,k}-(k+2)a_{n,k+2}.$$

Thus the entry in column $k+1$ is determined by columns $k$ and $k+2$ of the previous polynomial. Coefficients beyond the degree are read as zero.

## Remarks

- [The probabilists’ Hermite polynomials](probabilists-hermite.md)
- [The constant coefficient in the next Hermite polynomial](constant-coefficient-step.md)

## Sources

- Keith Y. Patarroyo, [*A digression on Hermite polynomials*](https://arxiv.org/pdf/1901.01648v1), arXiv:1901.01648v1 (7 January 2019), §2.1, p. 6, Lemma 3, (5)–(6), for the underlying polynomial recurrence. The coefficient statement, with its shifted indices, is given by the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.coeff_hermite_succ_succ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Hermite/Basic.lean#L77 "Polynomial.coeff_hermite_succ_succ").
