# Coefficients of the translated binomial truncation

For integers $1\le k<n$, let $P_{n,k}(X)=\sum_{i=0}^k\binom ni X^i$ in $\mathbb Q[X]$. Then $P_{n,k}(X-1)=\sum_{j=0}^k c_jX^j$, where for $0\le j\le k$,

$$
\begin{aligned}
c_j&=\sum_{i=j}^k(-1)^{i-j}\binom ni\binom ij\\
&=(-1)^{k-j}\binom nj\binom{n-j-1}{k-j}\\
&=(-1)^{k-j}\frac{\prod_{i=0}^k(n-i)}{j!(k-j)!(n-j)}.
\end{aligned}
$$

## Depends on

- [The initial terms of a binomial expansion over the rationals](binomial-truncation-over-the-rationals.md)

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://doi.org/10.1016/j.jnt.2010.08.004), *Journal of Number Theory* **131** (2011), no. 2, 300–308 (not read; unverified). In the [arXiv version read](https://arxiv.org/pdf/1306.0758v1), 4 June 2013, §1, coefficient sum and (1), p. 2.
- Mathlib, [`Nat.choose_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L161-L169) and [`Int.alternating_sum_range_choose_eq_choose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Sum.lean#L177-L183), for the binomial identities.
