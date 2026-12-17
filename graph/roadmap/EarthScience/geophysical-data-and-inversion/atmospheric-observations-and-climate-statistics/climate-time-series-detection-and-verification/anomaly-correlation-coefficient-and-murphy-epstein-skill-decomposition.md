# Anomaly Correlation Coefficient and Murphy–Epstein MSE skill decomposition

Relative to the sample climatology, the mean-squared-error skill score of an anomaly forecast splits exactly as $\mathrm{MSESS} = r^2 - (r - s_f/s_o)^2 - ((\bar f - \bar o)/s_o)^2$, where $r$ is the anomaly correlation; hence $\mathrm{MSESS} \le r^2$, with equality exactly when $s_f/s_o = r$ and $\bar f = \bar o$.

**Setting.** Forecast anomalies $f_1, \dots, f_n$ and verifying observed anomalies $o_1, \dots, o_n$, $n \ge 2$, are given at grid points or times $i$ with weights $w_i > 0$, $\sum_i w_i = 1$ (for grid points, normalized [cell areas](../../area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md)). Define the weighted means, standard deviations and anomaly correlation coefficient

$$
\bar f = \sum_i w_i f_i, \quad \bar o = \sum_i w_i o_i, \quad s_f^2 = \sum_i w_i (f_i - \bar f)^2, \quad s_o^2 = \sum_i w_i (o_i - \bar o)^2, \quad r = \frac{\sum_i w_i (f_i - \bar f)(o_i - \bar o)}{s_f\,s_o} ,
$$

assuming $s_o > 0$, and $s_f > 0$ whenever $r$ is used. Let $\mathrm{MSE} = \sum_i w_i (f_i - o_i)^2$, and take as reference the constant forecast $\bar o$, whose mean squared error is $s_o^2$; set $\mathrm{MSESS} = 1 - \mathrm{MSE}/s_o^2$.

**Theorem.** Assume $s_f > 0$.

**1. MSE split.** $\mathrm{MSE} = (\bar f - \bar o)^2 + s_f^2 + s_o^2 - 2 r s_f s_o$.

**2. Skill decomposition.**

$$
\mathrm{MSESS} = r^2 - \Bigl(r - \frac{s_f}{s_o}\Bigr)^2 - \Bigl(\frac{\bar f - \bar o}{s_o}\Bigr)^2 .
$$

**3. Bound.** $\mathrm{MSESS} \le r^2 \le 1$, with $\mathrm{MSESS} = r^2$ exactly when both $s_f/s_o = r$ and $\bar f = \bar o$. The first condition says the weighted least-squares regression of observations on forecasts, whose slope is $r\,s_o/s_f$, has unit slope (no conditional bias in this linear sense); the second is no unconditional bias. Neither alone suffices: with equal weights, $o = (-1, 1)$ and $f = (-2, 2)$ have equal means and $r = 1$ but $\mathrm{MSESS} = 0$. If $r \le 0$, then $\mathrm{MSESS} < 0$.

**Proof.** (1) Write $f_i - o_i = (\bar f - \bar o) + (f_i - \bar f) - (o_i - \bar o)$, square, and average with weights; cross terms with the constant vanish because weighted deviations from the weighted mean sum to zero. (2) Divide by $s_o^2$, subtract from $1$, and complete the square: $2r\,s_f/s_o - s_f^2/s_o^2 = r^2 - (r - s_f/s_o)^2$. (3) Both subtracted terms are squares, $|r| \le 1$ by Cauchy–Schwarz, and for $r \le 0$ the score equals $2r\,s_f/s_o - s_f^2/s_o^2 - ((\bar f - \bar o)/s_o)^2 < 0$.

**Conventions and boundary cases.** If $s_f = 0$ the forecast is constant and $r$ is undefined; the same square expansion as in item 1 gives $\mathrm{MSE} = (\bar f - \bar o)^2 + s_o^2$, so $\mathrm{MSESS} = -((\bar f - \bar o)/s_o)^2 \le 0$. Against a long-term climatology (anomaly $0$) instead of the sample mean, the reference error becomes $s_o^2 + \bar o^2$ and the decomposition gains corresponding terms. The uncentered anomaly correlation, computed without removing $\bar f$ and $\bar o$, can differ from $r$ when the means are nonzero (for $o = f = (0, 2)$ both equal $1$).

## Depends on

- [Cell areas of a latitude partition are nonnegative and sum to 4πR²](../../area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md)

## Proof depends on

None.

## Sources

- A. H. Murphy and E. S. Epstein, Skill Scores and Correlation Coefficients in Model Verification, Mon. Wea. Rev. 117 (1989), 572–582, [DOI:10.1175/1520-0493(1989)117<0572:SSACCI>2.0.CO;2](https://doi.org/10.1175/1520-0493%281989%29117%3C0572:SSACCI%3E2.0.CO;2)
- D. S. Wilks, Statistical Methods in the Atmospheric Sciences, 4th ed., Elsevier (2019), Section 9.5, [DOI:10.1016/C2017-0-03921-6](https://doi.org/10.1016/C2017-0-03921-6)
