# Optimal stop-loss retention minimizing value-at-risk

Let the aggregate loss $X \ge 0$ have mean $\mathbb E[X] > 0$, survival function $S_X(x) = \Pr\{X > x\}$, and a distribution function that is continuous and one-to-one on $(0, \infty)$, with a possible atom at $0$; let $S_X^{-1}$ be the inverse of $S_X$ on $(0, S_X(0))$. Under a stop-loss treaty with retention $d > 0$ the insurer retains $X_I = X \wedge d$, cedes $(X - d)_+$ and pays the expected-value premium $\delta(d) = (1 + \rho)\,\mathbb E[(X - d)_+]$ $= (1+\rho)\int_d^\infty S_X(x)\,dx$ with safety loading $\rho > 0$; its total cost is $T = X_I + \delta(d)$. For $0 < \alpha < S_X(0)$ let $\mathrm{VaR}_T(d, \alpha) = \inf\{x : \Pr\{T > x\} \le \alpha\}$ and $\mathrm{CTE}_T(d, \alpha)$ $= \mathbb E[T \mid T \ge \mathrm{VaR}_T(d, \alpha)]$, and put $\rho^* = 1/(1 + \rho)$.

A retention $d^* > 0$ with $\mathrm{VaR}_T(d^*, \alpha) = \min_{d > 0} \mathrm{VaR}_T(d, \alpha)$ exists if and only if

$$\alpha < \rho^* < S_X(0) \qquad\text{and}\qquad S_X^{-1}(\alpha) \ge S_X^{-1}(\rho^*) + \delta\bigl(S_X^{-1}(\rho^*)\bigr).$$

When it exists, $d^* = S_X^{-1}(\rho^*)$ and the minimal value-at-risk is $\mathrm{VaR}_T(d^*, \alpha) = d^* + \delta(d^*)$. In particular a minimizer exists, with this value, whenever $\alpha < \rho^* < S_X(0)$ and $S_X^{-1}(\alpha) \ge (1 + \rho)\,\mathbb E[X]$.

## Depends on

- [Stop Loss Transform](../../../capped-loss-layers/stop-loss-transform.md): stop-loss premium E[(X - d)_+].
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): S_X^{-1}(p) is the quantile of X at 1 - p.
- [Value at risk at level α](../../../../asset-pricing-and-financial-risk/part-02/value-at-risk/value-at-risk.md): value at risk of the total cost.
- [Layer-cake formula for powers](../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): with $p = 1$ applied to $(X - d)_+$, and $\Pr\{X \ge x\} = S_X(x)$ for $x > 0$ because the distribution function is continuous on $(0, \infty)$, it gives the stated identity $\mathbb E[(X - d)_+] = \int_d^\infty S_X(x)\,dx$.

## Proof depends on

- [Value at risk of the total cost under a stop-loss treaty](value-at-risk-of-the-total-cost-under-stop-loss.md): formula (2.4) is minimized over d.
- [Derivative of an interval integral at the upper endpoint](../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): $\delta(d) = (1 + \rho)\bigl(\mathbb E[X] - \int_0^d S_X(x)\,dx\bigr)$, and $S_X$ is bounded, measurable and continuous at every $d > 0$, so $d + \delta(d)$ has derivative $1 - (1 + \rho) S_X(d)$ on $(0, \infty)$.
- [Integral of a derivative on an ordered interval](../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): on each $[a, b] \subset (0, \infty)$, $d + \delta(d)$ changes by the integral of that derivative, which is $\le 0$ below $S_X^{-1}(\rho^*)$ and $\ge 0$ above it; so $d + \delta(d)$ decreases and then increases, with its minimum at $S_X^{-1}(\rho^*)$.

## Sources

- J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR and CTE risk measures", *ASTIN Bulletin* 37(1):93–112, 2007, <https://doi.org/10.2143/AST.37.1.2020800>, Section 1 (setting and standing assumptions), Theorem 2.1 and Corollary 2.1.
