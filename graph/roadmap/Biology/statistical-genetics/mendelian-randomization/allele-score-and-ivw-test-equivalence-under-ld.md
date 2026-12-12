# Allele score and IVW test equivalence under LD

When genetic variants are correlated (in linkage disequilibrium), the summarized-data allele score estimate and the uncorrected inverse-variance-weighted ratio can each be used to test the null hypothesis of no causal effect of a risk factor on an outcome. This page asks when the two tests agree.

Let $\hat\beta_{Xk}$ and $\hat\beta_{Yk}$, $k=1,\dots,K$, be the summarized associations of $K$ variants with a risk factor and an outcome. Let $\sigma_{Yk}>0$ be the standard error of $\hat\beta_{Yk}$, the outcome standard error, and let $\rho_{k_1k_2}$ be the correlation between variants $k_1$ and $k_2$ ($\rho_{kk}=1$). For pre-specified weights $w=(w_1,\dots,w_K)$, the [summarized-data allele score estimator](summarized-data-allele-score-estimator.md) is $\hat\beta_{SSw}=\sum_kw_k\hat\beta_{Yk}\sigma_{Yk}^{-2}\big/\sum_kw_k\hat\beta_{Xk}\sigma_{Yk}^{-2}$, and the uncorrected IVW ratio (the [inverse-variance-weighted estimator](ivw.md) formula applied to correlated variants) is $\hat\beta_{SSt}=\sum_k\hat\beta_{Xk}\hat\beta_{Yk}\sigma_{Yk}^{-2}\big/\sum_k\hat\beta_{Xk}^2\sigma_{Yk}^{-2}$. With correlated variants, their leading-order standard errors are
$$\operatorname{se}(\hat\beta_{SSw})=\frac{\bigl(\sum_{k_1,k_2}\rho_{k_1k_2}w_{k_1}w_{k_2}\sigma_{Yk_1}^{-1}\sigma_{Yk_2}^{-1}\bigr)^{1/2}}{\bigl|\sum_kw_k\hat\beta_{Xk}\sigma_{Yk}^{-2}\bigr|},\qquad \operatorname{se}(\hat\beta_{SSt})=\frac{\bigl(\sum_{k_1,k_2}\rho_{k_1k_2}\hat\beta_{Xk_1}\hat\beta_{Xk_2}\sigma_{Yk_1}^{-1}\sigma_{Yk_2}^{-1}\bigr)^{1/2}}{\sum_k\hat\beta_{Xk}^2\sigma_{Yk}^{-2}}.$$
Assume both denominators are nonzero and both standard errors are positive. The test statistic of each method is its estimate divided by its standard error.

**Theorem.** With correlated variants and these standard errors, for $w_k=\hat\beta_{Xk}$ the two test statistics $\hat\beta_{SSt}/\operatorname{se}(\hat\beta_{SSt})$ and $\hat\beta_{SSw}/\operatorname{se}(\hat\beta_{SSw})$ coincide, so the two methods reject the causal null together.

## Remarks

The source's claims beyond the statement above. "However, the expression in equation (4) will not be an estimate of the causal effect as it is affected by correlation between the IVs" (Burgess, Dudbridge and Thompson 2016, §4.2).

## Depends on

- [Inverse-variance-weighted estimator](ivw.md)
- [Summarized-data allele score estimator](summarized-data-allele-score-estimator.md)

## Proof depends on

None.

## Expansion

For the test equivalence, $w=\hat\beta_X$ makes the allele score estimate equal the IVW ratio. The two standard-error expressions then have the same numerator and the same denominator, so the ratios agree.

## Sources

- S. Burgess, F. Dudbridge, S. G. Thompson, *Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods*, Statistics in Medicine (2016), <https://doi.org/10.1002/sim.6835> (PMCID: PMC4832315). Section 4.1, equation (8), and Section 4.2, equation (9) and the paragraph following it.
