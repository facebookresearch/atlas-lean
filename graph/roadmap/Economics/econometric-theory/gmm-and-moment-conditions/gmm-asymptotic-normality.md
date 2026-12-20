# Asymptotic normality of the generalized method of moments estimator

Under interior consistency, continuous moment differentiability with full-column-rank Jacobian $G$, and a central limit theorem for the sample moments, the GMM estimator is $\sqrt{n}$-asymptotically normal with a sandwich covariance matrix.

Let $\hat{\theta}_n$ be a consistent [GMM estimator](gmm-consistency.md) for $\theta_0 \in \operatorname{int}(\Theta) \subseteq \mathbb{R}^k$ with $\hat{W}_n \xrightarrow{p} W \succ 0$. Assume:

1. $g(W_i, \theta)$ is continuously differentiable in $\theta$ on an open neighborhood $\mathcal{N}$ of $\theta_0$, with $\hat{G}_n(\theta) = \nabla_\theta \bar{g}_n(\theta)$ converging uniformly in probability on $\mathcal{N}$ to $G(\theta) = \mathbb{E}[\nabla_\theta g(W, \theta)]$, where $G = G(\theta_0) \in \mathbb{R}^{m \times k}$ has full column rank $k$ (so $G^\top W G$ is invertible);
2. the scaled sample moments $\sqrt{n}\,\bar{g}_n(\theta_0)$ converge in distribution to $\mathcal{N}(0, \Omega)$ with symmetric positive-definite long-run covariance $\Omega \in \mathbb{R}^{m \times m}$.

**Theorem (Hansen 1982; Newey–McFadden 1994, Theorem 3.2).** The GMM estimator satisfies

$$
\sqrt{n}\bigl(\hat{\theta}_n - \theta_0\bigr) \xrightarrow{d} \mathcal{N}\bigl(0, V(W)\bigr),
$$

where the asymptotic sandwich covariance matrix is

$$
V(W) = \bigl(G^\top W G\bigr)^{-1} G^\top W \Omega W G \bigl(G^\top W G\bigr)^{-1}.
$$

**Proof sketch.** With probability tending to $1$, $\hat{\theta}_n \in \mathcal{N}$ satisfies the first-order condition $\hat{G}_n^\top \hat{W}_n \bar{g}_n(\hat{\theta}_n) = 0$. Expanding $\bar{g}_n(\hat{\theta}_n)$ around $\theta_0$ by the mean value theorem and inverting the converging Hessian factor gives

$$
\sqrt{n}\bigl(\hat{\theta}_n - \theta_0\bigr) = -\bigl(G^\top W G\bigr)^{-1} G^\top W \sqrt{n}\,\bar{g}_n(\theta_0) + o_p(1),
$$

yielding $\mathcal{N}(0, V(W))$ by Slutsky's theorem.

## Depends on

- [Generalized method of moments model and estimator](gmm-moment-model-and-estimator.md)
- [Consistency of the generalized method of moments estimator](gmm-consistency.md)
- [Sandwich covariance](../../../Probability/linear-models-multivariate/panel-data-models/generalized-estimating-equations/sandwich-covariance.md)

## Proof depends on

- [Consistency of the generalized method of moments estimator](gmm-consistency.md)
- [Sandwich covariance](../../../Probability/linear-models-multivariate/panel-data-models/generalized-estimating-equations/sandwich-covariance.md)
- [Slutsky's theorem (product form)](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/mul-of-tendsto-in-measure-const.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Theorem 3.1 (pp. 1039–1043).
- Whitney K. Newey and Daniel McFadden, "Chapter 36: Large sample estimation and hypothesis testing", *Handbook of Econometrics*, Vol. 4, Elsevier, 1994, pp. 2111–2245, [doi:10.1016/S1573-4412(05)80005-4](https://doi.org/10.1016/S1573-4412(05)80005-4), Section 3.1, Theorem 3.2 (p. 2145).
