# Strong-instrument asymptotic normality of two-stage least squares

Under fixed full-rank first-stage coefficients $\Pi$ and conditional homoskedasticity, the 2SLS estimator is $\sqrt{n}$-consistent, asymptotically normal, and efficient within the class of linear GMM estimators based on $\mathbb{E}[Z_i(y_i - X_i^\top \beta_0)] = 0$.

Consider the [linear IV model](linear-iv-model-and-2sls-estimator.md) with i.i.d. observations $(y_i, X_i, Z_i)$ having finite fourth moments, fixed $\Pi \in \mathbb{R}^{m \times k}$ of full column rank $k$, $Q_{ZZ} = \mathbb{E}[Z_i Z_i^\top] \succ 0$, $\mathbb{E}[Z_i \varepsilon_i] = 0$, and homoskedastic errors $\mathbb{E}[\varepsilon_i^2 \mid Z_i] = \sigma_\varepsilon^2 > 0$.

**Theorem.** As $n \to \infty$, $\hat{\beta}_{\mathrm{2SLS}} \xrightarrow{p} \beta_0$ and

$$
\sqrt{n}\bigl(\hat{\beta}_{\mathrm{2SLS}} - \beta_0\bigr) \xrightarrow{d} \mathcal{N}\Bigl(0,\, \sigma_\varepsilon^2 \bigl(\Pi^\top Q_{ZZ} \Pi\bigr)^{-1}\Bigr).
$$

Furthermore, under conditional homoskedasticity, $\hat{\beta}_{\mathrm{2SLS}}$ attains the Hansen optimal GMM variance bound for the moment restrictions $\mathbb{E}[Z_i (y_i - X_i^\top \beta_0)] = 0$.

**Proof sketch.** Substituting $Y = X \beta_0 + \varepsilon$ gives

$$
\hat{\beta}_{\mathrm{2SLS}} - \beta_0 = \left(\frac{1}{n} X^\top P_Z X\right)^{-1} \left(\frac{1}{n} X^\top P_Z \varepsilon\right).
$$

By the weak law of large numbers, $n^{-1} Z^\top Z \xrightarrow{p} Q_{ZZ} \succ 0$, $n^{-1} Z^\top X \xrightarrow{p} Q_{ZZ} \Pi$ (so $n^{-1} X^\top P_Z X \xrightarrow{p} \Pi^\top Q_{ZZ} \Pi \succ 0$), and $n^{-1} Z^\top \varepsilon \xrightarrow{p} 0$, yielding consistency $\hat{\beta}_{\mathrm{2SLS}} \xrightarrow{p} \beta_0$ directly without requiring a compact parameter space. For asymptotic normality, $n^{-1/2} Z^\top \varepsilon$ converges in distribution to $\mathcal{N}(0, \sigma_\varepsilon^2 Q_{ZZ})$ by the multivariate CLT, and applying Slutsky (or [GMM asymptotic normality](../gmm-and-moment-conditions/gmm-asymptotic-normality.md) with $G = -Q_{ZZ}\Pi$, $\Omega = \sigma_\varepsilon^2 Q_{ZZ}$, and $W = Q_{ZZ}^{-1} = \sigma_\varepsilon^2 \Omega^{-1}$) yields variance $\sigma_\varepsilon^2 (\Pi^\top Q_{ZZ} \Pi)^{-1}$.

## Depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md)
- [Asymptotic normality of the generalized method of moments estimator](../gmm-and-moment-conditions/gmm-asymptotic-normality.md)

## Proof depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md)
- [Asymptotic normality of the generalized method of moments estimator](../gmm-and-moment-conditions/gmm-asymptotic-normality.md)
- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](../gmm-and-moment-conditions/hansen-optimal-weighting-and-efficiency-bound.md)
- [L² weak law of large numbers](../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)
- [Multivariate central limit theorem](../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Slutsky's theorem (product form)](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/mul-of-tendsto-in-measure-const.md)

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Section 3 (pp. 1039–1045).
- Douglas Staiger and James H. Stock, "Instrumental Variables Regression with Weak Instruments", *Econometrica* 65(3):557–586, 1997, [doi:10.2307/2171753](https://doi.org/10.2307/2171753), Section 2 (p. 559).
