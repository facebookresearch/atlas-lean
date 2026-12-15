# MR-Lasso estimator

For $J$ variants indexed by $j$, let $\hat\beta_{Xj}$ and $\hat\beta_{Yj}$ be the fixed exposure and outcome association estimates, and let $\sigma_{Yj}>0$ be the outcome standard errors. Fix $\lambda>0$. Choose a slope $\hat\theta$ and variant-specific intercepts $\hat\theta_{0j}$ that jointly minimize

$$\sum_{j=1}^{J} \sigma_{Yj}^{-2} \bigl(\hat\beta_{Yj} - \theta_{0j} - \theta \hat\beta_{Xj}\bigr)^2 + \lambda \sum_{j=1}^{J} |\theta_{0j}|$$

over all real slopes and intercepts; the minimizer need not be unique. Report the chosen slope, the fitted intercepts, and the [inverse-variance-weighted estimate](ivw.md) recomputed using exactly the variants with $\hat\theta_{0j}=0$. By convention this refit is zero when the selected variants have zero total weight, including when none are selected.

## Remarks

The source's claims beyond the statement above. On the unpenalized case, Rees et al. (“Lasso penalization”, after Eq. (7)) write that when $\lambda=0$, “the parameters in Eq (7) are not identified.” Slob and Burgess (§2.4, after Eq. (6)) describe increasing the tuning parameter “step-by-step until one step before there is more heterogeneity in the ratio estimates for variants included in the analysis than expected by chance alone.” On the outlier-robust methods they write (§2.4, first paragraph): “They provide consistent estimates under the same assumptions as the IVW method for the set of genetic variants that are not identified as outliers.”

## Sources

- E. A. W. Slob and S. Burgess, *A comparison of robust Mendelian randomization methods using summary data*, Genet. Epidemiol. 44 (2020), 313–329. <https://doi.org/10.1002/gepi.22295> (PMCID: PMC7317850) Methods, "Outlier-robust methods", Equations (5) and (6).
- J. M. B. Rees, A. M. Wood, F. Dudbridge and S. Burgess, *Robust methods in Mendelian randomization via penalization of heterogeneous causal estimates*, PLoS ONE 14 (2019), no. 9, e0222362. <https://doi.org/10.1371/journal.pone.0222362> "Lasso penalization", Equation (7).
