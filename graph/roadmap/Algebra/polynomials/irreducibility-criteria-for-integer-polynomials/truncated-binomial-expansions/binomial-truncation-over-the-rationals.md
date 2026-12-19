# The initial terms of a binomial expansion over the rationals

For integers $1\le k<n$, the truncation of $(1+X)^n$ through degree $k$ is

$$
P_{n,k}(X)=\sum_{j=0}^k\binom nj X^j\in\mathbb Q[X].
$$

Each coefficient is the image in $\mathbb Q$ of the natural number $\binom nj=n!/(j!(n-j)!)$.

## Depends on

- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://doi.org/10.1016/j.jnt.2010.08.004), *Journal of Number Theory* **131** (2011), no. 2, 300–308 (not read; unverified). In the [arXiv version read](https://arxiv.org/pdf/1306.0758v1), 4 June 2013, §1, first paragraph, p. 1.
- Mathlib, [`Nat.choose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L45-L54), for the binomial coefficient.
