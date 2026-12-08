# Q-aggregation estimator and sharp oracle inequality

The $Q$-aggregation estimator minimizes a convex combination of the empirical risk of a mixture $f_\theta$ and the weighted average of individual empirical risks plus a linear prior-complexity penalty, achieving sharp minimax-optimal oracle inequalities both in expectation and with high probability for model-selection aggregation.

Let $n \ge 1$, let $\mathcal{D} = \{f_1, \dots, f_M\}$ ($M \ge 2$) be a dictionary of bounded measurable predictors with $|f_j(x)| \le b$, let $(X_1, Y_1), \dots, (X_n, Y_n) \stackrel{\text{i.i.d.}}{\sim} P$ with squared loss $\hat{R}_n(f) = \frac{1}{n} \sum_{i=1}^n (f(X_i) - Y_i)^2$, let $\pi = (\pi_1, \dots, \pi_M) \in \Delta_M$ be a strictly positive prior distribution on $\{1, \dots, M\}$, and let $\nu \in (0, 1)$ (canonically $\nu = 1/2$) and $\beta > 0$. Define the **$Q$-aggregation estimator** $\hat{f}^Q = f_{\hat{\theta}^Q}$ by minimizing over the probability simplex $\Delta_M$ the convex functional

$$
\hat{\theta}^Q \in \arg\min_{\theta \in \Delta_M} \left\{(1 - \nu) \hat{R}_n(f_\theta) + \nu \sum_{j=1}^M \theta_j \hat{R}_n(f_j) + \frac{\beta}{n} \sum_{j=1}^M \theta_j \log\left(\frac{1}{\pi_j}\right)\right\}.
$$

Under bounded responses or sub-Gaussian noise with variance proxy $\sigma^2$ and bounded regression function (random design as in Lecué–Rigollet Theorem 2.1, or fixed design in Dai–Rigollet–Zhang Theorem 3.1), for sufficiently large $\beta \ge c_0 (b^2 + \sigma^2)$ and every $\delta \in (0, 1)$, with probability at least $1 - \delta$ (and simultaneously in expectation),

$$
R(\hat{f}^Q) \le \min_{1 \le j \le M} \left\{R(f_j) + \frac{\beta}{n} \log\left(\frac{1}{\pi_j}\right)\right\} + \frac{C (b^2 + \sigma^2) \log(1/\delta)}{n},
$$

achieving leading constant $1$ and optimal $O\bigl(\frac{\log M + \log(1/\delta)}{n}\bigr)$ deviation bounds where standard exponential-weights aggregation fails to concentrate at $O(1/n)$ in high probability.

## Depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Suboptimality of selectors for model-selection aggregation](erm-suboptimality-for-model-selection-aggregation.md)

## Proof depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Oracle inequalities for the Gibbs posterior](../../pac-bayes-bounds/pac-bayes-kl-and-catoni-bounds/gibbs-posterior-oracle-inequality.md)
- [Bernstein's inequality](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)

## Expansion

A complete expansion structures the proof of Dai–Rigollet–Zhang (2012) and Lecué–Rigollet (2014) in three steps:

1. **Exact variance-bonus identity.** Rewrite the $Q$-functional as $\hat{R}_n(f_\theta) + \nu \sum_{j=1}^M \theta_j \|f_j - f_\theta\|_n^2 + \frac{\beta}{n} \sum_{j=1}^M \theta_j \log(1/\pi_j)$, showing that the interpolation injects an explicit empirical variance bonus $\nu \sum_j \theta_j \|f_j - f_\theta\|_n^2$.
2. **First-order optimality over the simplex.** Apply the KKT / variational inequality for $\hat{\theta}^Q$ against any comparator $e_k \in \Delta_M$ to bound $\hat{R}_n(f_{\hat{\theta}^Q}) - \hat{R}_n(f_k)$ in terms of the dispersion bonus and prior penalty.
3. **High-probability Bernstein control of cross terms.** Cancel the quadratic variance terms from Bernstein's inequality against the $\nu$-weighted dispersion bonus (yielding optimal high-probability deviation bounds in both fixed and random design).

## Sources

- G. Lecué and P. Rigollet, *Optimal learning with Q-aggregation*, The Annals of Statistics 42(1) (2014), 211–224, Theorem 2.1. <https://doi.org/10.1214/13-AOS1190>
- D. Dai, P. Rigollet, and T. Zhang, *Deviation optimal learning using greedy Q-aggregation*, The Annals of Statistics 40(3) (2012), 1878–1905, Theorem 3.1. <https://doi.org/10.1214/12-AOS1025>
