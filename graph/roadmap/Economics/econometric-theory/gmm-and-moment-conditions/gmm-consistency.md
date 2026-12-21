# Consistency of the generalized method of moments estimator

Under compact parameter space, unique population moment zero, positive-definite limit weighting matrix, and uniform convergence of sample moments, the GMM estimator converges in probability to the true parameter $\theta_0$.

Consider a [GMM moment model](gmm-moment-model-and-estimator.md) with true parameter $\theta_0 \in \Theta \subseteq \mathbb{R}^k$ and sample objective $\hat{Q}_n(\theta)$. Assume:

1. $\Theta$ is compact, $g_0(\theta) = \mathbb{E}[g(W, \theta)]$ is continuous on $\Theta$, and $g_0(\theta) = 0 \iff \theta = \theta_0$;
2. $\hat{W}_n \xrightarrow{p} W$ where $W \in \mathbb{R}^{m \times m}$ is symmetric positive definite;
3. uniform weak law of large numbers:

    $$
    \sup_{\theta \in \Theta} \bigl\|\bar{g}_n(\theta) - g_0(\theta)\bigr\| \xrightarrow{p} 0.
    $$

**Theorem (Hansen 1982; Newey–McFadden 1994, Theorem 2.1).** Any sequence $\hat{\theta}_n \in \Theta$ satisfying $\hat{Q}_n(\hat{\theta}_n) \le \inf_\Theta \hat{Q}_n + o_p(1)$ is weakly consistent:

$$
\hat{\theta}_n \xrightarrow{p} \theta_0.
$$

**Proof sketch.** Define $Q_0(\theta) = g_0(\theta)^\top W g_0(\theta)$. Positive definiteness of $W$ and global identification imply $Q_0(\theta) > 0 = Q_0(\theta_0)$ for every $\theta \neq \theta_0$. Uniform convergence of $\bar{g}_n$ to $g_0$ and $\hat{W}_n \xrightarrow{p} W$ on compact $\Theta$ imply $\sup_\Theta |\hat{Q}_n - Q_0| \xrightarrow{p} 0$. By compactness, for every $\varepsilon > 0$ the separation $\delta = \inf_{\|\theta - \theta_0\| \ge \varepsilon} Q_0(\theta)$ is strictly positive, so $\mathbb{P}(\|\hat{\theta}_n - \theta_0\| \ge \varepsilon)$ is bounded above by $\mathbb{P}(Q_0(\hat{\theta}_n) \ge \delta) \to 0$.

## Depends on

- [Generalized method of moments model and estimator](gmm-moment-model-and-estimator.md)

## Proof depends on

- [Generalized method of moments model and estimator](gmm-moment-model-and-estimator.md)
- [Continuous mapping for convergence in probability to a constant](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Theorem 2.1 (pp. 1035–1037).
- Whitney K. Newey and Daniel McFadden, "Chapter 36: Large sample estimation and hypothesis testing", *Handbook of Econometrics*, Vol. 4, Elsevier, 1994, pp. 2111–2245, [doi:10.1016/S1573-4412(05)80005-4](https://doi.org/10.1016/S1573-4412(05)80005-4), Section 2.1, Theorem 2.1 (pp. 2121–2123, applied to GMM).
