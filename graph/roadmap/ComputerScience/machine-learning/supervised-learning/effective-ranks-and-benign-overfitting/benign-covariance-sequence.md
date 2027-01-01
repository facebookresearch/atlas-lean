# Benign covariance sequence

Fix a real threshold multiplier $b>1$. For each positive integer sample size $n$, let $\Sigma_n$ be a nonzero covariance operator with summable eigenvalues, and write $k_n^*=k^*(\Sigma_n,n,b)$. The sequence $(\Sigma_n)_{n\ge1}$ is benign for this threshold if $k_n^*$ is finite for all sufficiently large $n$ and

$$
\lim_{n\to\infty}\frac{r_0(\Sigma_n)}{n}=\lim_{n\to\infty}\frac{k_n^*}{n}=\lim_{n\to\infty}\frac{n}{R_{k_n^*}(\Sigma_n)}=0.
$$

The limits involving $k_n^*$ are taken on the range of sufficiently large $n$ where the cutoff is finite.

## Depends on

- [First tail meeting the effective-rank threshold](effective-rank-cutoff.md)
- [Effective rank $r_k$](eff-rank.md)
- [Effective rank $R_k$](eff-rank-large.md)

## Proof depends on

None.

## Sources

- Peter L. Bartlett, Philip M. Long, Gábor Lugosi and Alexander Tsigler, "Benign Overfitting in Linear Regression", Proceedings of the National Academy of Sciences (2020), arXiv:1906.11300v3, Section 3.1, definition of a benign sequence immediately before Theorem 6, p. 7.
