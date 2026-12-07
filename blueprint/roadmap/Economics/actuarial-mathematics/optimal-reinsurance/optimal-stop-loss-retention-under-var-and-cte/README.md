# Optimal stop-loss retention under VaR and CTE

Let the aggregate loss $X \ge 0$ have positive mean and a distribution function that is continuous and one-to-one on $(0, \infty)$, an atom at $0$ allowed, with survival function $S_X$; let a stop-loss treaty with retention $d > 0$ carry the expected-value premium $\delta(d) = (1 + \rho)\,\mathbb E[(X - d)_+]$ with loading $\rho > 0$, put $\rho^* = 1/(1+\rho)$, and let $0 < \alpha < S_X(0)$. A retention minimizing the value-at-risk at level $\alpha$ of the insurer's total cost (retained loss plus premium) exists exactly when $\alpha < \rho^* < S_X(0)$ and $S_X^{-1}(\alpha) \ge S_X^{-1}(\rho^*) + \delta(S_X^{-1}(\rho^*))$, and it is then the $(1 - \rho^*)$-quantile $S_X^{-1}(\rho^*)$ of the loss. Minimizing the conditional tail expectation instead, a minimizer exists exactly when $0 < \alpha \le \rho^* < S_X(0)$, and it is the same retention when $\alpha < \rho^*$.

## Idea

The retained loss is capped at $d$, so the value-at-risk of the total cost is $d + \delta(d)$ while $d$ is below the loss quantile at level $\alpha$, and $S_X^{-1}(\alpha) + \delta(d)$ beyond it. The derivative of $d + \delta(d)$ is $1 - (1+\rho) S_X(d)$ for $d > 0$, which changes sign at $S_X^{-1}(\rho^*)$; the optimal retention therefore depends only on the loss distribution and the loading, not on the confidence level, whenever a minimizer exists (the existence condition on the VaR page).

## Statements

- [Optimal stop-loss retention minimizing value-at-risk](var-optimal-stop-loss-retention.md): the main result.
- [Optimal stop-loss retention minimizing conditional tail expectation](cte-optimal-stop-loss-retention.md): the tail-expectation version.
- [Value at risk of the total cost under a stop-loss treaty](value-at-risk-of-the-total-cost-under-stop-loss.md): the objective minimized in the main result.
- [Conditional tail expectation of the total cost under a stop-loss treaty](conditional-tail-expectation-of-the-total-cost-under-stop-loss.md): the objective of the tail-expectation version.
- [Optimal stop-loss retentions for exponential and Pareto losses](optimal-stop-loss-retentions-for-exponential-and-pareto-losses.md): explicit retentions and existence thresholds.
- [Law and correlation of a two-risk Bernoulli individual model](law-and-correlation-of-a-two-risk-bernoulli-individual-model.md): a dependent individual risk model the retentions apply to.
