# Conservativeness of HC0–HC3 variance estimators

In a completely randomized experiment with many covariates, this page compares the heteroskedasticity-consistent variance estimators HC0 to HC3, built from the residuals of the arm-wise regressions, with the asymptotic variance of the regression-adjusted estimator of the average treatment effect.

**Setting (finite-population randomization model).** Units $i = 1,\dots,n$ have fixed potential outcomes $Y_i(1), Y_i(0)$ and covariates $x_i \in \mathbb R^p$; the covariate matrix $X = (x_1,\dots,x_n)^\top$ is centered ($\mathbf 1^\top X = 0$) with rank $p$. A completely random set $T_1$ of $n_1$ units is treated ([complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp.md)), the other $n_0 = n - n_1$ units ($T_0$) are controls, and the only randomness is the treatment assignment. Unit $i \in T_t$ shows the observed outcome $Y_i^{\mathrm{obs}} = Y_i(t)$.

Let $(\mu_t, \beta_t) = \big(n^{-1}\sum_i Y_i(t),\ (X^\top X)^{-1}X^\top Y(t)\big)$ be the population least-squares coefficients of $Y(t)$ on $(\mathbf 1, X)$, $e(t) = Y(t) - \mu_t\mathbf 1 - X\beta_t$ the potential residuals with entries $e_i(t)$, $H = X(X^\top X)^{-1}X^\top$ with diagonal entries $H_{ii}$ and $\kappa = \max_i H_{ii} \in [p/n, 1]$ the maximum leverage.

**Estimators.** For $t \in \{0,1\}$ regress the observed outcomes of arm $t$ on $(1, X_t)$, where $X_t$ is the submatrix of the rows of $X$ with indices in $T_t$, with intercept $\hat\mu_t$ and covariate coefficient $\hat\beta_t$. The sample residuals are $\hat e_i = Y_i^{\mathrm{obs}} - \hat\mu_t - x_i^\top\hat\beta_t$ for $i \in T_t$. Let $H_t = X_t(X_t^\top X_t)^{-1}X_t^\top$ and $H_{t,ii}$ its diagonal entry for unit $i$. For $i \in T_t$ the rescaled residual is $\tilde e_{i,j} = \zeta_i\hat e_i$, with $\zeta_i = 1$ for HC0, $\zeta_i = \{(n-1)/(n-p)\}^{1/2}$ for HC1, $\zeta_i = (1 - H_{t,ii})^{-1/2}$ for HC2 and $\zeta_i = (1 - H_{t,ii})^{-1}$ for HC3, and

$$\hat\sigma^2_{\mathrm{HC}j} = \frac{n}{n_1(n_1-1)}\sum_{i\in T_1}\tilde e_{i,j}^2 + \frac{n}{n_0(n_0-1)}\sum_{i\in T_0}\tilde e_{i,j}^2, \qquad j = 0,1,2,3.$$

The asymptotic variance is

$$\sigma_n^2 = n_1^{-1}\sum_{i=1}^n e_i^2(1) + n_0^{-1}\sum_{i=1}^n e_i^2(0) - n^{-1}\sum_{i=1}^n\{e_i(1) - e_i(0)\}^2 .$$

**Assumptions.** (A1) $n/n_1 = O(1)$, $n/n_0 = O(1)$; (A2) $\kappa\log p = o(1)$; (A3) the correlation of $e(1)$ and $e(0)$ exceeds $-1+\eta$ for a fixed $\eta > 0$; (A4) $E_\infty^2/(nE_2) = o(1)$, where $E_2 = n^{-1}\max\{\|e(0)\|_2^2, \|e(1)\|_2^2\}$ and $E_\infty = \max\{\|e(0)\|_\infty, \|e(1)\|_\infty\}$.

**Theorem.** Under (A1)–(A4), the HC0–HC3 variance estimators $\hat\sigma^2_{\mathrm{HC}j}$ are asymptotically conservative: $\hat\sigma^2_{\mathrm{HC}j}/\sigma_n^2 \ge 1 - o_P(1)$.

## Depends on

- [Expectation of a statistic under complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp.md)

## Proof depends on

None.

## Sources

- Lihua Lei and Peng Ding, "Regression adjustment in completely randomized experiments with a diverging number of covariates", Biometrika (2020), <https://doi.org/10.1093/biomet/asaa103>. arXiv:1806.07585; numbering as in arXiv:1806.07585v3: Section 2 (Eqs. (1)–(11) and (13)–(15)); Assumptions 1–4 (Section 3.1); Theorem 3.5.
