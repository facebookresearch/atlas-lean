# Generalized method of moments model and estimator

A generalized method of moments (GMM) model identifies a finite-dimensional parameter $\theta_0 \in \Theta \subseteq \mathbb{R}^k$ through $m \ge k$ population moment restrictions $\mathbb{E}[g(W_i, \theta_0)] = 0$, estimated by minimizing a quadratic form in the sample moments.

A **GMM moment model** specifies:

- a parameter space $\Theta \subseteq \mathbb{R}^k$ ($k \ge 1$), a sample space $\mathcal{W}$, stationary ergodic observations $W_1, W_2, \ldots$ given by $W_{i+1} = X \circ T^{i}$ ($i \ge 0$), the orbit of a random variable $X$ under a measure-preserving ergodic shift $T$ of the underlying probability space, and a moment function $g : \mathcal{W} \times \mathbb{R}^k \to \mathbb{R}^m$, defined for every parameter in $\mathbb{R}^k$, jointly measurable on $\mathcal{W} \times \Theta$ and with $g(W_i, \theta)$ integrable for every $i$ and every $\theta \in \Theta$, with $m \ge k$ ($m = k$ is just-identified; $m > k$ is overidentified);
- a true parameter $\theta_0 \in \Theta$ satisfying **global identification**: for every $i$ and every $\theta \in \Theta$, $\mathbb{E}[g(W_i, \theta)] = 0$ if and only if $\theta = \theta_0$;
- a sequence of random symmetric positive-semidefinite weighting matrices $\hat{W}_n \in \mathbb{R}^{m \times m}$ converging in probability, entrywise (that is, in measure), to a deterministic symmetric positive-definite matrix $W \succ 0$.

Writing the sample moment vector $\bar{g}_n(\theta) = \frac{1}{n} \sum_{i=1}^{n} g(W_i, \theta)$, the **GMM estimator** $\hat{\theta}_n$ minimizes the quadratic criterion

$$
\hat{Q}_n(\theta) = \bar{g}_n(\theta)^\top \hat{W}_n \bar{g}_n(\theta)
$$

over $\theta \in \Theta$.

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Section 2 (pp. 1030–1034).
- Whitney K. Newey and Daniel McFadden, "Chapter 36: Large sample estimation and hypothesis testing", *Handbook of Econometrics*, Vol. 4, Elsevier, 1994, pp. 2111–2245, [doi:10.1016/S1573-4412(05)80005-4](https://doi.org/10.1016/S1573-4412(05)80005-4), Section 1.2 (pp. 2116–2118).
