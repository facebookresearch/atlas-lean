# Optimal stop-loss retentions for exponential and Pareto losses

In the setting of the [optimal stop-loss retention minimizing value-at-risk](var-optimal-stop-loss-retention.md), with safety loading $\rho > 0$, $\rho^* = 1/(1+\rho)$ and $0 < \alpha < 1$:

1. If $X$ is exponential with mean $\mu > 0$, $S_X(x) = e^{-x/\mu}$, then a retention minimizing $\mathrm{CTE}_T(\cdot, \alpha)$ exists if and only if $\alpha \le \rho^*$, and for $\alpha < \rho^*$ it is $\mu \log(1 + \rho)$. A retention minimizing $\mathrm{VaR}_T(\cdot, \alpha)$ exists if and only if $\alpha \le \rho^*/e$; it is then $d^* = \mu \log(1+\rho)$, and the minimal value-at-risk is $\mu\,(\log(1+\rho) + 1)$.
2. If $X$ is Pareto with $S_X(x) = \bigl(\theta/(\theta + x)\bigr)^a$ for $x \ge 0$, where $\theta > 0$ and $a > 1$, then a retention minimizing $\mathrm{CTE}_T(\cdot, \alpha)$ exists if and only if $\alpha \le \rho^*$, and for $\alpha < \rho^*$ it is $\theta\,\bigl((1+\rho)^{1/a} - 1\bigr)$. A retention minimizing $\mathrm{VaR}_T(\cdot, \alpha)$ exists if and only if $\alpha \le \rho^* \bigl((a-1)/a\bigr)^a$; it is then $d^* = \theta\,\bigl((1+\rho)^{1/a} - 1\bigr)$, and the minimal value-at-risk is $\theta\,\bigl((1+\rho)^{1/a}\, a/(a-1) - 1\bigr)$.

## Depends on

- [Optimal stop-loss retention minimizing value-at-risk](var-optimal-stop-loss-retention.md): the setting, $\mathrm{VaR}_T$, $\delta$ and $\rho^*$.
- [Optimal stop-loss retention minimizing conditional tail expectation](cte-optimal-stop-loss-retention.md): $\mathrm{CTE}_T$.

## Proof depends on

- [Optimal stop-loss retention minimizing value-at-risk](var-optimal-stop-loss-retention.md): a minimizer exists exactly when $\alpha < \rho^*$ and $S_X^{-1}(\alpha) \ge d_0 + \delta(d_0)$ with $d_0 = S_X^{-1}(\rho^*)$, and then $d^* = d_0$ with minimal value $d_0 + \delta(d_0)$, where $\delta(d) = (1+\rho)\int_d^\infty S_X(x)\,dx$. Here $S_X^{-1}(p) = -\mu \log p$ in the exponential case and $S_X^{-1}(p) = \theta\,(p^{-1/a} - 1)$ in the Pareto case, which give $d_0$ as stated. Exponential case: $\delta(d_0) = (1+\rho)\,\mu\, e^{-d_0/\mu} = (1 + \rho)\,\mu\,\rho^*$ $= \mu$, so the condition reads $-\mu \log \alpha \ge \mu \log(1+\rho) + \mu$, that is $\alpha \le \rho^*/e$, which also gives $\alpha < \rho^*$. Pareto case: $\int_d^\infty S_X(x)\,dx = \theta^a (\theta + d)^{1-a}/(a-1)$ and $\theta + d_0 = \theta\,(1+\rho)^{1/a}$, so $\delta(d_0) = \theta\,(1+\rho)^{1/a}/(a-1)$ and $d_0 + \delta(d_0) = \theta\,\bigl((1+\rho)^{1/a} a/(a-1) - 1\bigr)$; the condition $\theta\,(\alpha^{-1/a} - 1) \ge d_0 + \delta(d_0)$ reads $\alpha^{-1/a} \ge (1+\rho)^{1/a}\, a/(a-1)$, that is $\alpha \le \rho^* \bigl((a-1)/a\bigr)^a$, which also gives $\alpha < \rho^*$.
- [Optimal stop-loss retention minimizing conditional tail expectation](cte-optimal-stop-loss-retention.md): both laws are continuous with $S_X(0) = 1 > \rho^*$, so a minimizer exists exactly when $\alpha \le \rho^*$, and it is $S_X^{-1}(\rho^*) = d_0$ when $\alpha < \rho^*$.

## Sources

- J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR and CTE risk measures", *ASTIN Bulletin* 37(1):93–112, 2007, <https://doi.org/10.2143/AST.37.1.2020800>, Examples 2.1, 2.2, 3.1 and 3.2 (numerical instances with $\mu = 1000$; $\theta = 2000$, $a = 3$; $\alpha = 0.1$; $\rho = 0.2$ and $\rho = 2.7$). The closed forms and existence thresholds are the theorems' conditions evaluated at these two laws.
