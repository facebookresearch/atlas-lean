# Optimal stop-loss retention under VaR and CTE

For an expected-value reinsurance premium with loading $\rho$, the retention of a stop-loss treaty that minimizes the value-at-risk at level $\alpha$ of the insurer's total cost (retained loss plus premium), when it exists, is the $(1 - \rho^*)$-quantile $S_X^{-1}(\rho^*)$ of the loss with $\rho^* = 1/(1+\rho)$; minimizing the conditional tail expectation instead gives the same retention when $\alpha < \rho^*$, under the weaker existence condition $0 < \alpha \le \rho^* < S_X(0)$.

## Idea

The retained loss is capped at $d$, so the value-at-risk of the total cost is $d + \delta(d)$ while $d$ is below the loss quantile at level $\alpha$, and $S_X^{-1}(\alpha) + \delta(d)$ beyond it. The derivative of $d + \delta(d)$ is $1 - (1+\rho) S_X(d)$ for $d > 0$, which changes sign at $S_X^{-1}(\rho^*)$; the optimal retention therefore depends only on the loss distribution and the loading, not on the confidence level, whenever a minimizer exists (the existence condition on the VaR page).

## Statements

- [Optimal stop-loss retention minimizing value-at-risk](var-optimal-stop-loss-retention.md): the main result.
- [Optimal stop-loss retention minimizing conditional tail expectation](cte-optimal-stop-loss-retention.md): the tail-expectation version.
- [Value at risk of the total cost under a stop-loss treaty](value-at-risk-of-the-total-cost-under-stop-loss.md): the objective minimized in the main result.
- [Conditional tail expectation of the total cost under a stop-loss treaty](conditional-tail-expectation-of-the-total-cost-under-stop-loss.md): the objective of the tail-expectation version.
