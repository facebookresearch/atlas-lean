# Worked capstone: empirical mean versus median-of-means under variance alone

Over unit-variance mean-zero real distributions, Catoni's Proposition 6.2 yields a polynomial lower bound $\frac{1}{n \eta^2}(1 - \frac{1}{n^2 \eta^2})^{n-1}$ on the tail of the empirical mean, whereas Lugosi–Mendelson Theorem 2 bounds the median-of-means tail uniformly by $e^{-k/8} \le \delta$ at radius $2/\sqrt{\lfloor n/k \rfloor}$.

Let $\mathcal{P}_{0, 1}$ be the class of Borel probability distributions on $\mathbb{R}$ with mean $\mu = 0$ and variance $\sigma^2 = 1$ (no higher moments assumed), let $\delta \in (0, 1)$, set $k = \lceil 8 \log(1/\delta) \rceil$, and let $n \ge k$:

1. **Polynomial tail lower bound for the empirical mean (Catoni Proposition 6.2).** For every deviation $\eta > 1/n$, there exists a symmetric three-point law $P \in \mathcal{P}_{0, 1}$ supported on $\{-n\eta, 0, n\eta\}$ such that the empirical mean $\hat{\mu}_n$ of $n$ i.i.d. draws from $P$ satisfies

$$
\mathbb{P}_{P^{\otimes n}}(|\hat{\mu}_n| \ge \eta) \ge \frac{1}{n \eta^2} \left(1 - \frac{1}{n^2 \eta^2}\right)^{n - 1}.
$$

The page assumes $\eta > 1/n$; Catoni's Proposition 6.2 is stated for every deviation level $\eta > 0$.

2. **Uniform sub-Gaussian accuracy of median-of-means (Lugosi–Mendelson Theorem 2).** Simultaneously for every $P \in \mathcal{P}_{0, 1}$, partitioning $n$ i.i.d. observations into $k$ disjoint blocks of size $m = \lfloor n / k \rfloor$ yields

$$
\sup_{P \in \mathcal{P}_{0, 1}} \mathbb{P}_{P^{\otimes n}}\left(|\hat{\mu}_{\mathrm{MoM}}| > \frac{2}{\sqrt{\lfloor n / k \rfloor}}\right) \le e^{-k/8} \le \delta.
$$

## Depends on

- [Failure of the empirical mean under finite variance](empirical-mean-heavy-tailed-lower-bound.md)
- [Sub-Gaussian deviation bound for univariate median-of-means](univariate-median-of-means-sub-gaussian-bound.md)

## Proof depends on

- [Failure of the empirical mean under finite variance](empirical-mean-heavy-tailed-lower-bound.md)
- [Sub-Gaussian deviation bound for univariate median-of-means](univariate-median-of-means-sub-gaussian-bound.md)

## Sources

- O. Catoni, *Challenging the empirical mean and empirical variance: a deviation study*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 48(4) (2012), 1148–1185, Proposition 6.2. <https://doi.org/10.1214/11-AIHP454>
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Section 2 and Theorem 2. <https://doi.org/10.1007/s10208-019-09427-x>
