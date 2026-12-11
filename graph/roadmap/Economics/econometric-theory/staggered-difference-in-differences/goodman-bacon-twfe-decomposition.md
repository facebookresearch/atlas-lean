# Goodman-Bacon decomposition of two-way fixed effects under staggered timing

In a balanced staggered-adoption panel, the static two-way fixed effects (TWFE) slope equals an exact variance-weighted average of all canonical $2 \times 2$ difference-in-differences contrasts, including forbidden comparisons that use already-treated cohorts as controls.

Consider a balanced $N \times T$ [staggered-adoption panel](staggered-adoption-panel-and-parallel-trends.md) with $K$ distinct finite adoption cohorts $2 \le g_1 < \dots < g_K \le T$ (unit shares $n_k > 0$, treated time fractions $\bar{D}_k = (T - g_k + 1) / T$) plus a never-treated group $U$ (unit share $n_U > 0$). Let $\tilde{D}_{it} = D_{it} - \bar{D}_i - \bar{D}_t + \bar{D}$ be the double-demeaned treatment indicator with positive variance $\widehat{V}^D = \frac{1}{N T} \sum_{i, t} \tilde{D}_{it}^2 > 0$, and let $\hat{\beta}_{\mathrm{TWFE}}$ be the OLS slope on $D_{it}$ in $Y_{it} = \alpha_i + \gamma_t + \beta D_{it} + u_{it}$.

For any cohorts $k < \ell$, write $\hat{\beta}^{2 \times 2}_{k U}$ for the $2 \times 2$ DiD comparing cohort $k$ to $U$ across $t < g_k$ and $t \ge g_k$, $\hat{\beta}^{2 \times 2}_{k \ell, k}$ for cohort $k$ vs. not-yet-treated $\ell$ across $t < g_k$ and $g_k \le t < g_\ell$, and $\hat{\beta}^{2 \times 2}_{\ell k, \ell}$ for cohort $\ell$ vs. **already-treated** $k$ across $g_k \le t < g_\ell$ and $t \ge g_\ell$.

**Theorem (Goodman-Bacon 2021, Theorem 1).** The static TWFE estimator decomposes identically as

$$
\hat{\beta}_{\mathrm{TWFE}} = \sum_{k=1}^{K} s_{k U} \hat{\beta}^{2 \times 2}_{k U} + \sum_{k < \ell} \Bigl( s_{k \ell}^{k} \hat{\beta}^{2 \times 2}_{k \ell, k} + s_{\ell k}^{\ell} \hat{\beta}^{2 \times 2}_{\ell k, \ell} \Bigr),
$$

with explicit nonnegative weights summing to $1$:

$$
s_{k U} = \frac{(n_k + n_U)^2\, n_{kU}(1 - n_{kU})\, \bar{D}_k (1 - \bar{D}_k)}{\widehat{V}^D}, \qquad s_{k \ell}^{k} = \frac{\bigl((n_k + n_\ell)(1 - \bar{D}_\ell)\bigr)^2 n_{k\ell}(1 - n_{k\ell})\, \frac{\bar{D}_k - \bar{D}_\ell}{1 - \bar{D}_\ell}\, \frac{1 - \bar{D}_k}{1 - \bar{D}_\ell}}{\widehat{V}^D}, \qquad s_{\ell k}^{\ell} = \frac{\bigl((n_k + n_\ell)\bar{D}_k\bigr)^2 n_{k\ell}(1 - n_{k\ell})\, \frac{\bar{D}_\ell}{\bar{D}_k}\, \frac{\bar{D}_k - \bar{D}_\ell}{\bar{D}_k}}{\widehat{V}^D},
$$

with $n_{kU} = n_k / (n_k + n_U)$ and $n_{k\ell} = n_k / (n_k + n_\ell)$; equivalently,

$$
s_{k U} = \frac{n_k n_U \bar{D}_k (1 - \bar{D}_k)}{\widehat{V}^D}, \qquad s_{k \ell}^{k} = \frac{n_k n_\ell (\bar{D}_k - \bar{D}_\ell)(1 - \bar{D}_k)}{\widehat{V}^D}, \qquad s_{\ell k}^{\ell} = \frac{n_k n_\ell \bar{D}_\ell (\bar{D}_k - \bar{D}_\ell)}{\widehat{V}^D}.
$$

**Proof sketch.** By the Frisch–Waugh–Lovell theorem, $\hat{\beta}_{\mathrm{TWFE}}$ equals the sample covariance of $\tilde{Y}_{it}$ and $\tilde{D}_{it}$ divided by $\widehat{V}^D$. Expressing $\tilde{D}_{it}$ via cohort-level differences and decomposing the double sum over pairs of cohorts $(k, \ell)$ and timing windows $t < g_k$, $g_k \le t < g_\ell$, $t \ge g_\ell$ yields the exact linear combination of $2 \times 2$ DiD contrasts with the weights above summing to $1$.

## Depends on

- [Staggered-adoption panel design and cohort parallel trends](staggered-adoption-panel-and-parallel-trends.md)

## Proof depends on

- [Staggered-adoption panel design and cohort parallel trends](staggered-adoption-panel-and-parallel-trends.md)
- [Frisch–Waugh–Lovell theorem](../../../Probability/linear-models-multivariate/frisch-waugh-lovell-theorem/frisch-waugh-lovell.md)
- [Within (fixed-effects) estimator of a panel](../../../Probability/linear-models-multivariate/panel-data-models/fixed-effects-panel-regression/within-estimator.md)
- [The saturated two-by-two regression interaction is the four-cell mean contrast](../../../Probability/linear-models-multivariate/ordinary-least-squares/saturated-two-by-two-regression/ols-estimator-two-by-two-design-interact.md)

## Sources

- Andrew Goodman-Bacon, "Difference-in-differences with variation in treatment timing", *Journal of Econometrics* 225(2):254–277, 2021, [doi:10.1016/j.jeconom.2021.03.014](https://doi.org/10.1016/j.jeconom.2021.03.014), Section 2, Theorem 1 (pp. 256–259, Equations (6)–(10)).
