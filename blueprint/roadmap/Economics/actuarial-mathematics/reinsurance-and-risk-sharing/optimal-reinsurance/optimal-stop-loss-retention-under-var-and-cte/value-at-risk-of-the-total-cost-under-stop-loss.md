# Value at risk of the total cost under a stop-loss treaty

Let the aggregate loss $X \ge 0$ have survival function $S_X(x) = \Pr\{X > x\}$ and a distribution function that is continuous and one-to-one on $(0, \infty)$, with a possible atom at $0$, and let $S_X^{-1}$ be the inverse of $S_X$ on $(0, S_X(0))$. Under a stop-loss treaty with retention $d > 0$ the insurer retains $X \wedge d$ and pays the premium $\delta(d) = (1 + \rho)\,\mathbb E[(X - d)_+]$, $\rho > 0$; its total cost is $T = X \wedge d + \delta(d)$. For $0 < \alpha < S_X(0)$ let $\mathrm{VaR}_T(d, \alpha) = \inf\{x : \Pr\{T > x\} \le \alpha\}$ and $\mathrm{CTE}_T(d, \alpha)$ $= \mathbb E[T \mid T \ge \mathrm{VaR}_T(d, \alpha)]$.

For each $d > 0$ and $0 < \alpha < S_X(0)$,

$$\mathrm{VaR}_T(d, \alpha) = \begin{cases} d + \delta(d), & 0 < d \le S_X^{-1}(\alpha), \\ S_X^{-1}(\alpha) + \delta(d), & d > S_X^{-1}(\alpha). \end{cases}$$

In particular, for fixed $d$ the value at risk is the same for all $\alpha \in (0, S_X(d)]$, because the retained loss is bounded by $d$.

## Expansion

Statement prerequisites:

- [Stop Loss Transform](../../../capped-loss-layers/stop-loss-transform.md): stop-loss premium.
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): quantile of X.
- [Value at risk at level α](../../../../asset-pricing-and-financial-risk/part-02/value-at-risk/value-at-risk.md): value at risk.

Proof prerequisites:

- [The quantile function as a generalized inverse of the cdf](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md): the value at risk of the retained loss X ∧ d is computed from its survival function (2.1) through the characterization Q(u) <= x iff u <= F(x).

## Sources

- J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR and CTE risk measures", *ASTIN Bulletin* 37(1):93–112, 2007, <https://doi.org/10.2143/AST.37.1.2020800>, equations (2.1)–(2.3) and Proposition 2.1, formula (2.4).
