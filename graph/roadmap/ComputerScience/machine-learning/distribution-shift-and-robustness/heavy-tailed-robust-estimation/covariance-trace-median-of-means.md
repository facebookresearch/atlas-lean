# Factor-two covariance trace estimation by median of means

Let $d\ge 1$ be an integer, and let $X$ be a centered random vector in $\mathbb R^d$ with finite fourth moment and covariance $\Sigma=\mathbb E[XX^\top]$. Write $\langle\cdot,\cdot\rangle$ and $\|\cdot\|_2$ for the Euclidean inner product and norm, and $\operatorname{Tr}$ for the sum of diagonal entries. Suppose $L\ge 1$ and $(\mathbb E|\langle X,u\rangle|^4)^{1/4}\le L(\mathbb E|\langle X,u\rangle|^2)^{1/2}$ for every $u\in\mathbb R^d$. Given $N\ge 1$ independent copies $X_1,\ldots,X_N$ and $0<\delta<1$, set $k=\lceil\log(1/\delta)\rceil$, where $\log$ is the natural logarithm. When $N\ge k$, split the first $k\lfloor N/k\rfloor$ observations into $k$ consecutive blocks of size $\lfloor N/k\rfloor$. Let $\widehat t$ be any median of the block averages of $\|X_i\|_2^2$, so that at least half the averages are at most $\widehat t$ and at least half are at least $\widehat t$. There is a constant $C(L)\ge 1$ depending only on $L$ such that, if $N\ge C(L)k$, then with probability at least $1-\delta$,

$$
\tfrac12\operatorname{Tr}(\Sigma)\le \widehat t\le 2\operatorname{Tr}(\Sigma).
$$

## Depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Univariate median-of-means estimator](univariate-median-of-means-estimator.md)

## Proof depends on

- [Sub-Gaussian deviation bound for univariate median-of-means](univariate-median-of-means-sub-gaussian-bound.md)

## Sources

- S. Mendelson and N. Zhivotovskiy, Robust covariance estimation under $L_4$–$L_2$ norm equivalence, The Annals of Statistics 48(3) (2020), 1648–1664, doi:10.1214/19-AOS1862; arXiv:1809.10462v2, Section 2, Stage 1, equation (19).
