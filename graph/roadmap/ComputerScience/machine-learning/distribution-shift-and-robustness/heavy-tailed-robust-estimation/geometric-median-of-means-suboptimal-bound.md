# Deviation bound for the geometric median-of-means estimator

Under finite covariance $\Sigma$, Minsker's geometric median-of-means estimator achieves error $11\sqrt{\operatorname{Tr}(\Sigma) \log(1.4/\delta)/n}$, improving exponentially in $\delta$ over the empirical mean while coupling $\operatorname{Tr}(\Sigma)$ and $\log(1.4/\delta)$ multiplicatively.

Let $d \ge 1$ and $n \ge 2$ be integers, and let $X_1, \dots, X_n$ be i.i.d. random vectors in $\mathbb{R}^d$ with mean $\mu$ and finite covariance matrix $\Sigma$ ($\operatorname{Tr}(\Sigma) = \mathbb{E}[\|X_1 - \mu\|_2^2] < \infty$). Let $\delta \in (0, 1)$, set $\alpha_* = 7/18$, $p_* = 0.1$, and $\psi(\alpha_*; p_*) = (1 - \alpha_*) \log\frac{1 - \alpha_*}{1 - p_*} + \alpha_* \log\frac{\alpha_*}{p_*}$, and define the block count

$$
k = \left\lfloor \frac{\log(1/\delta)}{\psi(\alpha_*; p_*)} \right\rfloor + 1 \le \left\lfloor 3.5 \log\left(\frac{1}{\delta}\right) \right\rfloor + 1,
$$

assuming $\delta$ is such that $k \le n / 2$. Then the geometric median-of-means estimator $\hat{\mu}_{\mathrm{GMoM}}$ on $k$ disjoint blocks of size $\lfloor n/k \rfloor$ satisfies (Minsker Corollary 4.1)

$$
\mathbb{P}\left(\|\hat{\mu}_{\mathrm{GMoM}} - \mu\|_2 \ge 11 \sqrt{\frac{\operatorname{Tr}(\Sigma) \log(1.4 / \delta)}{n}}\right) \le \delta.
$$

The proof combines Minsker's deterministic majority-ball lemma for the geometric median (Lemma 2.1) with Markov's inequality on $\|\hat{\mu}_j - \mu\|_2^2$ and the binary-KL binomial tail bound on the number of outlier blocks.

## Depends on

- [Geometric median-of-means estimator](geometric-median-of-means-estimator.md)
- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Geometric median-of-means estimator](geometric-median-of-means-estimator.md)
- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Exponential moment of the binary relative entropy of an empirical Bernoulli mean](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/exponential-moment-binary-kl-empirical-mean.md)

## Sources

- S. Minsker, *Geometric median and robust estimation in Banach spaces*, Bernoulli 21(4) (2015), 2308–2335, Lemma 2.1 and Corollary 4.1. <https://doi.org/10.3150/14-BEJ645>
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Section 3.2. <https://doi.org/10.1007/s10208-019-09427-x>
