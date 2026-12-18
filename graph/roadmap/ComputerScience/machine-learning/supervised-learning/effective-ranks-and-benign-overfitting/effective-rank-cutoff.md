# First tail meeting the effective-rank threshold

Let $\Sigma$ be a covariance operator on a real separable Hilbert space with summable eigenvalues $\lambda_1\ge\lambda_2\ge\cdots\ge0$, listed with multiplicity and padded with zeros if there are only finitely many positive eigenvalues. For a positive integer sample size $n$ and a real threshold multiplier $b\ge1$, define

$$
k^*(\Sigma,n,b)=\min\{k\in\mathbb Z_{\ge0}:\lambda_{k+1}>0\text{ and }r_k(\Sigma)\ge bn\}.
$$

Here $r_k(\Sigma)$ is the effective rank of the tail after deleting the first $k$ eigenvalues. If no index qualifies, set $k^*(\Sigma,n,b)=+\infty$.

## Depends on

- [Effective rank $r_k$](eff-rank.md)

## Proof depends on

None.

## Sources

- Peter L. Bartlett, Philip M. Long, Gábor Lugosi and Alexander Tsigler, "Benign Overfitting in Linear Regression", Proceedings of the National Academy of Sciences (2020), arXiv:1906.11300v3, Definition 3 and Theorem 4, pp. 5–6; Appendix F, Lemma 17.
