# Conditional tail expectation of the total cost under a stop-loss treaty

Let the aggregate loss $X \ge 0$ have survival function $S_X(x) = \Pr\{X > x\}$ and a distribution function that is continuous and one-to-one on $(0, \infty)$, with a possible atom at $0$, and let $S_X^{-1}$ be the inverse of $S_X$ on $(0, S_X(0))$. Under a stop-loss treaty with retention $d > 0$ the insurer retains $X \wedge d$ and pays the premium $\delta(d) = (1 + \rho)\,\mathbb E[(X - d)_+]$, $\rho > 0$; its total cost is $T = X \wedge d + \delta(d)$. For $0 < \alpha < S_X(0)$ let $\mathrm{VaR}_T(d, \alpha) = \inf\{x : \Pr\{T > x\} \le \alpha\}$ and $\mathrm{CTE}_T(d, \alpha)$ $= \mathbb E[T \mid T \ge \mathrm{VaR}_T(d, \alpha)]$.

For each $d > 0$ and $0 < \alpha < S_X(0)$,

$$\mathrm{CTE}_T(d, \alpha) = \begin{cases} d + \delta(d), & 0 < d \le S_X^{-1}(\alpha), \\ S_X^{-1}(\alpha) + \delta(d) + \dfrac{1}{\alpha}\displaystyle\int_{S_X^{-1}(\alpha)}^{d} S_X(x)\,dx, & d > S_X^{-1}(\alpha). \end{cases}$$

For $d \le S_X^{-1}(\alpha)$ the conditional tail expectation equals the value at risk, while for $d > S_X^{-1}(\alpha)$ it exceeds it.

## Depends on

- [Stop Loss Transform](../../../capped-loss-layers/stop-loss-transform.md): stop-loss premium.
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): quantile of X.
- [Value at risk at level α](../../../../asset-pricing-and-financial-risk/part-02/value-at-risk/value-at-risk.md): value at risk.

## Proof depends on

- [Value at risk of the total cost under a stop-loss treaty](value-at-risk-of-the-total-cost-under-stop-loss.md): the CTE is computed above the value at risk (2.4).
- [Layer-cake formula for powers](../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): with $p = 1$ applied to $(X \wedge d - v)_+$ for $v = S_X^{-1}(\alpha) < d$, and $\Pr\{X \ge x\} = S_X(x)$ for $x > 0$, it gives $\mathbb E[(X \wedge d - v)_+] = \int_v^d S_X(x)\,dx$, the integral in (3.5).

## Sources

- J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR and CTE risk measures", *ASTIN Bulletin* 37(1):93–112, 2007, <https://doi.org/10.2143/AST.37.1.2020800>, Proposition 3.1, formula (3.5), and Remark 3.1.
