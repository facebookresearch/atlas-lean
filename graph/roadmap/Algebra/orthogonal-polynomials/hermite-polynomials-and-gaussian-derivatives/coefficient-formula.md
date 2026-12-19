# All coefficients of the probabilists’ Hermite polynomials

For any natural numbers $n,k$, let $a_{n,k}$ be the coefficient of $X^k$ in $\mathrm{He}_n\in\mathbb Z[X]$. If $k>n$ or $n+k$ is odd, then $a_{n,k}=0$. Otherwise write $n=k+2j$. Then

$$a_{n,k}=(-1)^j\binom{n}{k}\prod_{r=1}^{j}(2r-1).$$

The empty product is $1$, so the formula covers the top coefficient without a negative double-factorial argument.

## Remarks

- [The probabilists’ Hermite polynomials](probabilists-hermite.md)

## Sources

- Keith Y. Patarroyo, [*A digression on Hermite polynomials*](https://arxiv.org/pdf/1901.01648v1), arXiv:1901.01648v1 (7 January 2019), §1.3, p. 4, (3), for the factorial form of the expansion. The pinned theorem gives its integer coefficients using a binomial coefficient and a double factorial, for all $n,k$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.coeff_hermite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Hermite/Basic.lean#L192 "Polynomial.coeff_hermite").
