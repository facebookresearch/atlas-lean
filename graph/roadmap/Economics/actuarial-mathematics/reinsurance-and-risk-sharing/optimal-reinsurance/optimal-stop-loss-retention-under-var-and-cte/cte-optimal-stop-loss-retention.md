# Optimal stop-loss retention minimizing conditional tail expectation

Let the aggregate loss $X \ge 0$ have mean $\mathbb E[X] > 0$, survival function $S_X(x) = \Pr\{X > x\}$, and a distribution function that is continuous and one-to-one on $(0, \infty)$, with a possible atom at $0$; let $S_X^{-1}$ be the inverse of $S_X$ on $(0, S_X(0))$. Under a stop-loss treaty with retention $d > 0$ the insurer retains $X_I = X \wedge d$, cedes $(X - d)_+$ and pays the expected-value premium $\delta(d) = (1 + \rho)\,\mathbb E[(X - d)_+]$ $= (1+\rho)\int_d^\infty S_X(x)\,dx$ with safety loading $\rho > 0$; its total cost is $T = X_I + \delta(d)$. For $0 < \alpha < S_X(0)$ let $\mathrm{VaR}_T(d, \alpha) = \inf\{x : \Pr\{T > x\} \le \alpha\}$ and $\mathrm{CTE}_T(d, \alpha)$ $= \mathbb E[T \mid T \ge \mathrm{VaR}_T(d, \alpha)]$, and put $\rho^* = 1/(1 + \rho)$.

A retention $\tilde d > 0$ with $\mathrm{CTE}_T(\tilde d, \alpha)$ $= \min_{d > 0} \mathrm{CTE}_T(d, \alpha)$ exists if and only if

$$0 < \alpha \le \rho^* < S_X(0).$$

When it exists, $\tilde d = S_X^{-1}(\rho^*)$ if $\alpha < \rho^*$, and $\tilde d \ge S_X^{-1}(\rho^*)$ if $\alpha = \rho^*$. The tail expectation used is $\mathbb E[T \mid T \ge \mathrm{VaR}_T]$; with a strict inequality in the conditioning event it would be undefined for small retentions, since $T \le d + \delta(d)$ and $\mathrm{VaR}_T(d, \alpha) = d + \delta(d)$ for $d \le S_X^{-1}(\alpha)$.

## Depends on

- [Stop Loss Transform](../../../capped-loss-layers/stop-loss-transform.md): stop-loss premium.
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): quantile of X.
- [Value at risk at level α](../../../../asset-pricing-and-financial-risk/part-02/value-at-risk/value-at-risk.md): CTE conditions on the value at risk.
- [Layer-cake formula for powers](../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): with $p = 1$ applied to $(X - d)_+$, and $\Pr\{X \ge x\} = S_X(x)$ for $x > 0$ because the distribution function is continuous on $(0, \infty)$, it gives the stated identity $\mathbb E[(X - d)_+] = \int_d^\infty S_X(x)\,dx$.

## Proof depends on

- [Conditional tail expectation of the total cost under a stop-loss treaty](conditional-tail-expectation-of-the-total-cost-under-stop-loss.md): formula (3.5) is minimized over d.
- [Derivative of an interval integral at the upper endpoint](../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): $S_X$ is bounded, measurable and continuous at every $d > 0$, so $d + \delta(d)$ has derivative $1 - (1 + \rho) S_X(d)$, and for $d > S_X^{-1}(\alpha)$ the second branch of (3.5) has derivative $S_X(d)\,(1/\alpha - 1/\rho^*)$.
- [Integral of a derivative on an ordered interval](../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the sign of those derivatives on subintervals of $(0, \infty)$ gives the monotonicity of each branch, decreasing then increasing for the first and increasing, constant or decreasing for the second as $\alpha <$, $=$ or $> \rho^*$.

## Sources

- J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR and CTE risk measures", *ASTIN Bulletin* 37(1):93–112, 2007, <https://doi.org/10.2143/AST.37.1.2020800>, definitions (1.6) and (1.8), Proposition 3.1, Remark 3.1 and Theorem 3.1.
