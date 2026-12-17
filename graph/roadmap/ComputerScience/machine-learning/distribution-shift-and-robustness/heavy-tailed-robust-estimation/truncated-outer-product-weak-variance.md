# Weak variance bound for truncated outer products

Let $d\ge 1$ be an integer and let $X$ be a centered random vector in $\mathbb R^d$ with finite fourth moment and covariance $\Sigma=\mathbb E[XX^\top]$. Use the Euclidean inner product $\langle\cdot,\cdot\rangle$ and norm $\|\cdot\|_2$. Suppose $L\ge 1$ and $(\mathbb E|\langle X,u\rangle|^4)^{1/4}\le L(\mathbb E|\langle X,u\rangle|^2)^{1/2}$ for every $u\in\mathbb R^d$. For $\alpha\ge 0$, let $Z$ equal $X$ on $\{\|X\|_2\le\alpha\}$ and zero elsewhere, and set $\widetilde\Sigma=\mathbb E[ZZ^\top]$. Define the weak standard deviation by

$$
R_Z=\sup_{\|u\|_2=\|v\|_2=1}\left(\mathbb E\left[\big(v^\top(ZZ^\top-\widetilde\Sigma)u\big)^2\right]\right)^{1/2},
$$

where $u,v\in\mathbb R^d$. Then

$$
R_Z\le \sup_{\substack{w\in\mathbb R^d\\ \|w\|_2=1}}(\mathbb E|\langle X,w\rangle|^4)^{1/2}\le L^2\|\Sigma\|_{\mathrm{op}},
$$

where $\|\Sigma\|_{\mathrm{op}}=\sup_{\|w\|_2=1}\|\Sigma w\|_2$.

## Depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

None.

## Sources

- S. Mendelson and N. Zhivotovskiy, Robust covariance estimation under $L_4$–$L_2$ norm equivalence, The Annals of Statistics 48(3) (2020), 1648–1664, doi:10.1214/19-AOS1862; arXiv:1809.10462v2, Definition 1.11, Section 2, equation (12), and Section 3, Lemma 3.1.
