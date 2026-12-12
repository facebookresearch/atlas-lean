# The efficiency loss of matching with M matches is less than 1/(2M)

Let $X$ be a random variable, $e(X) \in (0, 1)$ the propensity score, $\sigma_w^2(X) \ge 0$ the conditional variances of the potential outcomes and $\tau(X)$ the conditional average treatment effect. Put

$$
V^{\mathrm{eff}} = E\Bigl[\frac{\sigma_1^2(X)}{e(X)} + \frac{\sigma_0^2(X)}{1 - e(X)}\Bigr] + V_{\tau(X)}, \qquad V_{\tau(X)} = E[(\tau(X) - E\tau(X))^2],
$$

and, for an integer $M \ge 1$,

$$
V_M = V^{\mathrm{eff}} + \frac{1}{2M}E\Bigl[\Bigl(\frac{1}{e(X)} - e(X)\Bigr)\sigma_1^2(X) + \Bigl(\frac{1}{1 - e(X)} - (1 - e(X))\Bigr)\sigma_0^2(X)\Bigr].
$$

**Theorem.** Suppose $V^{\mathrm{eff}} < \infty$ and $E[e(X)\sigma_1^2(X) + (1 - e(X))\sigma_0^2(X)] > 0$. Then $V^{\mathrm{eff}} > 0$ and

$$
0 \le \frac{V_M - V^{\mathrm{eff}}}{V^{\mathrm{eff}}} < \frac{1}{2M}.
$$

In particular the excess is below $50\%$ for $M = 1$ and below $10\%$ for $M = 5$.

**Proof.** Write $S = E[\sigma_1^2/e + \sigma_0^2/(1 - e)]$ and $R = E[e\sigma_1^2 + (1 - e)\sigma_0^2]$. Both are finite: $S \le V^{\mathrm{eff}}$, and $R \le S$ because $e \le 1/e$ and $1 - e \le 1/(1 - e)$ on $(0, 1)$. Hence $V_M - V^{\mathrm{eff}} = (S - R)/(2M) \ge 0$. Since $R > 0$, also $S \ge R > 0$, and $V^{\mathrm{eff}} \ge S > 0$ because $V_{\tau(X)} \ge 0$. Therefore

$$
V_M - V^{\mathrm{eff}} = (S - R)/(2M) < S/(2M) \le V^{\mathrm{eff}}/(2M).
$$

The source's Theorem 5 shows, for a scalar covariate under its Assumptions 1–4, that $N\cdot\mathrm{Var}(\hat\tau_M) = V_M + o(1)$, and draws the bound

$$
(\lim N\mathrm{Var}(\hat\tau_M) - V^{\mathrm{eff}})/V^{\mathrm{eff}} < 1/(2M)
$$

from it; this page proves the bound from the formula for $V_M$, with the positivity that the source's Assumption 4(iii) (variances bounded away from zero) provides. The limit theorem itself is not stated here.

## Depends on

- [Nearest-neighbor matching estimator of the average treatment effect](matching-estimator.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof is the inequality written on the page.

## Sources

- A. Abadie and G. W. Imbens, "Large sample properties of matching estimators for average treatment effects", *Econometrica* 74(1):235–267, 2006, <https://doi.org/10.1111/j.1468-0262.2006.00655.x>: Section 3.4, Theorem 5 and the efficiency comparison that follows it.
