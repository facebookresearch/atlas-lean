# The effective-rank cutoff minimizes the trace-bound objective

Let $\Sigma$ have summable nonnegative eigenvalues $\lambda_i$ in nonincreasing order with multiplicity, indexed from $1$ and padded with zeros for finite rank. Let $n$ be a positive integer and $b\ge1$ a real number. Suppose the effective-rank cutoff $k^*=k^*(\Sigma,n,b)$ is finite, and set $S=\lambda_{k^*+1}r_{k^*}(\Sigma)$. Then the minimum over integer indices $\ell$ between $0$ and $k^*$ is attained at $k^*$ and has value

$$
\min_{\ell\in\{0,\ldots,k^*\}}\left(\frac{\ell}{bn}+\frac{bn\sum_{i>\ell}\lambda_i^2}{S^2}\right)=\frac{k^*}{bn}+\frac{bn}{R_{k^*}(\Sigma)}.
$$

## Depends on

- [First tail meeting the effective-rank threshold](effective-rank-cutoff.md)
- [Effective rank $r_k$](eff-rank.md)
- [Effective rank $R_k$](eff-rank-large.md)

## Proof depends on

None.

## Sources

- Peter L. Bartlett, Philip M. Long, Gábor Lugosi and Alexander Tsigler, "Benign Overfitting in Linear Regression", Proceedings of the National Academy of Sciences (2020), arXiv:1906.11300v3, Section 5, Lemma 17, p. 16; proof in Appendix F, pp. 26–27.
