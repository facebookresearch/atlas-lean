# Anderson–Rubin weak-instrument-robust hypothesis test

The Anderson–Rubin test evaluates the structural residual $Y - X \beta_0$ projected onto the instruments $Z$, achieving an exact $F_{m, n-m}$ null distribution under Gaussian errors and an asymptotic $\chi^2_m / m$ law under general homoskedastic errors, completely invariant to instrument strength.

Consider the [linear IV model](linear-iv-model-and-2sls-estimator.md) $Y = X \beta + \varepsilon$ with $m \ge 1$ instruments ($n > m$, $Z$ of full column rank $m$), $P_Z = Z (Z^\top Z)^{-1} Z^\top$, and $M_Z = I_n - P_Z$. To test the simple null hypothesis $H_0 : \beta = \beta_0$, define the **Anderson–Rubin statistic**:

$$
\mathrm{AR}(\beta_0) = \frac{(Y - X \beta_0)^\top P_Z (Y - X \beta_0) / m}{(Y - X \beta_0)^\top M_Z (Y - X \beta_0) / (n - m)}.
$$

**Theorem (Anderson–Rubin 1949; Staiger–Stock 1997).** Under $H_0 : \beta = \beta_0$:

1. **Exact finite-sample distribution:** If $\varepsilon \mid Z \sim \mathcal{N}(0, \sigma_\varepsilon^2 I_n)$ with $\sigma_\varepsilon^2 > 0$, then $\mathrm{AR}(\beta_0) \sim F_{m, n - m}$ exactly for every value of the first-stage matrix $\Pi$ (including $\Pi = 0$).
2. **Asymptotic validity under arbitrary instrument strength:** For i.i.d. homoskedastic errors $\mathbb{E}[\varepsilon_i \mid Z_i] = 0$ and $\mathbb{E}[\varepsilon_i^2 \mid Z_i] = \sigma_\varepsilon^2 > 0$ with $Z^\top Z / n \xrightarrow{p} Q_{ZZ} \succ 0$, $m \cdot \mathrm{AR}(\beta_0) \xrightarrow{d} \chi^2_m$ under strong, weak ($\Pi_n = C / \sqrt{n}$), or completely irrelevant ($\Pi = 0$) instruments.

**Proof sketch.** Under $H_0$, $Y - X\beta_0 = \varepsilon$ eliminates the endogenous regressor $X$ and the first-stage matrix $\Pi$ completely. Because $P_Z$ and $M_Z$ are orthogonal symmetric idempotent projections of ranks $m$ and $n - m$, Cochran's theorem under Gaussian errors makes $\varepsilon^\top P_Z \varepsilon / \sigma_\varepsilon^2$ and $\varepsilon^\top M_Z \varepsilon / \sigma_\varepsilon^2$ independent $\chi^2_m$ and $\chi^2_{n-m}$ variables, giving $\mathrm{AR}(\beta_0) \sim F_{m, n-m}$. Asymptotically, $\varepsilon^\top M_Z \varepsilon / (n - m)$ converges in probability to $\sigma_\varepsilon^2$ by the WLLN and the scaled numerator converges in distribution to $\chi^2_m$ by the multivariate CLT, continuous mapping, and Slutsky's theorem.

## Depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md)
- [Snedecor's $F$ law](../../../Probability/linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/map-div-chi-square-eq-snedecor-f.md)

## Proof depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md)
- [Snedecor's $F$ law](../../../Probability/linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/map-div-chi-square-eq-snedecor-f.md)
- [Cochran's theorem, projection form](../../../Probability/linear-models-multivariate/cochran-s-theorem/std-gaussian-map-norm-sq-star-projection.md)
- [Independence of squared lengths of orthogonal Gaussian projections](../../../Probability/linear-models-multivariate/cochran-s-theorem/i-indep-fun-norm-sq-star-projection-std.md)
- [Multivariate central limit theorem](../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [L² weak law of large numbers](../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)
- [Continuous mapping theorem, integral form](../../../Probability/convergence-of-measures/continuous-mapping-theorem/continuous-mapping.md)
- [Slutsky's theorem (ratio form)](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)

## Sources

- T. W. Anderson and Herman Rubin, "Estimation of the Parameters of a Single Equation in a Complete System of Stochastic Equations", *The Annals of Mathematical Statistics* 20(1):46–63, 1949, [doi:10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090), Section 3 (pp. 56–59).
- Douglas Staiger and James H. Stock, "Instrumental Variables Regression with Weak Instruments", *Econometrica* 65(3):557–586, 1997, [doi:10.2307/2171753](https://doi.org/10.2307/2171753), Section 3 (pp. 565–566).
