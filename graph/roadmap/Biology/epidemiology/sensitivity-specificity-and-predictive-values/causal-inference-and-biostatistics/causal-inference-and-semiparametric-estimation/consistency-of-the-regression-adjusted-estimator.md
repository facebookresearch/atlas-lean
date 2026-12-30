# Consistency of the regression-adjusted estimator

In a completely randomized experiment with many covariates, this page asks when the regression-adjusted estimator of the average treatment effect converges in probability to the true effect, for a fixed or a growing number of covariates.

**Setting (finite-population randomization model).** Units $i = 1,\dots,n$ have fixed potential outcomes $Y_i(1), Y_i(0)$ and covariates $x_i \in \mathbb R^p$; the covariate matrix $X = (x_1,\dots,x_n)^\top$ is centered ($\mathbf 1^\top X = 0$) with rank $p$. A completely random set $T_1$ of $n_1$ units is treated ([complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp.md)), the other $n_0 = n - n_1$ units ($T_0$) are controls, and the only randomness is the treatment assignment. The target is the [average treatment effect](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/ate.md) $\tau = n^{-1}\sum_i\{Y_i(1) - Y_i(0)\} = \mu_1 - \mu_0$.

Let $(\mu_t, \beta_t) = \big(n^{-1}\sum_i Y_i(t),\ (X^\top X)^{-1}X^\top Y(t)\big)$ be the population least-squares coefficients of $Y(t)$ on $(\mathbf 1, X)$, $e(t) = Y(t) - \mu_t\mathbf 1 - X\beta_t$ the potential residuals, $H = X(X^\top X)^{-1}X^\top$ with diagonal entries $H_{ii}$ and $\kappa = \max_i H_{ii} \in [p/n, 1]$ the maximum leverage. Let $E_2 = n^{-1}\max\{\|e(0)\|_2^2, \|e(1)\|_2^2\}$.

**Estimator.** For $t \in \{0,1\}$ regress the observed outcomes of arm $t$ on $(1, X_t)$, where $X_t$ is the submatrix of the rows of $X$ with indices in $T_t$, with intercept $\hat\mu_t$; set $\hat\tau_{\mathrm{adj}} = \hat\mu_1 - \hat\mu_0$ (equivalent to the treatment coefficient in the fully interacted regression of Lin). Consistent means $\hat\tau_{\mathrm{adj}} - \tau \to 0$ in probability as $n \to \infty$.

**Assumptions.** (A1) $n/n_1 = O(1)$, $n/n_0 = O(1)$; (A2) $\kappa\log p = o(1)$.

**Theorem.** Under (A1)–(A2), $\hat\tau_{\mathrm{adj}}$ is consistent if $E_2 = o\{n/(\kappa p + 1)\}$; in particular for fixed $p$ with $E_2 = o(n)$, or diverging $p$ with $E_2 = O(n/p)$.

## Depends on

- [Expectation of a statistic under complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp.md)
- [Finite-population average treatment effect](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/ate.md)

## Proof depends on

- [Variance of the difference in means under complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp-sq-diff-in-means-sub-ate.md)
- [Expansion of the regression-adjusted estimator](expansion-of-the-regression-adjusted-estimator.md)

## Sources

- Lihua Lei and Peng Ding, "Regression adjustment in completely randomized experiments with a diverging number of covariates", Biometrika (2020), <https://doi.org/10.1093/biomet/asaa103>. arXiv:1806.07585; numbering as in arXiv:1806.07585v3: Section 2 (Eqs. (1)–(10)); Assumptions 1–2 (Section 3.1); Theorem 3.2.
