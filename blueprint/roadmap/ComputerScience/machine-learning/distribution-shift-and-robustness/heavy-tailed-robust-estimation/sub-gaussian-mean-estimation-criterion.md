# Sub-Gaussian mean estimation criterion

A multivariate mean estimator is sub-Gaussian over finite-covariance distributions if its Euclidean error at confidence $1 - \delta$ matches the additive benchmark $\sqrt{\operatorname{Tr}(\Sigma)/n} + \sqrt{\|\Sigma\|_{\mathrm{op}} \log(1/\delta)/n}$.

Let $d \ge 1$ and $n \ge 1$ be integers, let $\mathcal{P}_2(\mathbb{R}^d)$ be the class of Borel probability measures on $\mathbb{R}^d$ with finite second moment $\mathbb{E}[\|X\|_2^2] < \infty$, and for $P \in \mathcal{P}_2(\mathbb{R}^d)$ denote its mean by $\mu(P) = \mathbb{E}_P[X]$ and covariance matrix by $\Sigma(P) = \mathbb{E}_P[(X - \mu(P))(X - \mu(P))^\top]$. Write $\|\Sigma\|_{\mathrm{op}} = \sup_{\|u\|_2 = 1} u^\top \Sigma u$ and $\operatorname{Tr}(\Sigma)$ for its spectral norm and trace.

Given confidence level $\delta \in (0, 1)$, a measurable estimator $\hat{\mu}_n : (\mathbb{R}^d)^n \to \mathbb{R}^d$ (possibly depending on $\delta$) is called **sub-Gaussian** with constant $C > 0$ over $\mathcal{P} \subseteq \mathcal{P}_2(\mathbb{R}^d)$ if, for every $P \in \mathcal{P}$ and i.i.d. sample $X_1, \dots, X_n \sim P$,

$$
\mathbb{P}\left(\|\hat{\mu}_n(X_1, \dots, X_n) - \mu(P)\|_2 > C\left(\sqrt{\frac{\operatorname{Tr}(\Sigma(P))}{n}} + \sqrt{\frac{\|\Sigma(P)\|_{\mathrm{op}} \log(1/\delta)}{n}}\right)\right) \le \delta.
$$

In dimension $d = 1$ with variance $\sigma^2$ and $\delta \le e^{-1}$, the right-hand radius is at most $2 C \sigma \sqrt{\log(1/\delta)/n}$. In high dimension the trace term and the logarithmic confidence term appear additively rather than multiplicatively.

## Depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/covariance-matrices/cov-matrix.md)
- [The covariance matrix is positive semidefinite](../../../../Probability/moments/covariance-matrices/pos-semidef-covariance-matrix.md)

## Sources

- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Section 3, Equation (3.1). <https://doi.org/10.1007/s10208-019-09427-x>
- G. Lugosi and S. Mendelson, *Sub-Gaussian estimators of the mean of a random vector*, The Annals of Statistics 47(2) (2019), 783–794, Section 1. <https://doi.org/10.1214/17-AOS1639>
