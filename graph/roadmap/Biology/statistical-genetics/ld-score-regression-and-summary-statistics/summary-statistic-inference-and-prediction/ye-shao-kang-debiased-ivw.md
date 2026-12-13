# Debiased inverse-variance-weighted MR estimator

With many weak instruments in two-sample summary-data Mendelian randomization, subtracting the squared exposure standard errors from the IVW denominator gives a consistent estimator, whereas ordinary IVW is attenuated toward zero by an explicit weighted ratio.

Let $p$ independent SNPs have $\hat\gamma_j\sim N(\gamma_j,\sigma_{Xj}^2)$ and $\hat\Gamma_j\sim N(\beta\gamma_j,\sigma_{Yj}^2)$, all independent with known variances, let $\kappa=p^{-1}\sum_j\gamma_j^2/\sigma_{Xj}^2$, and assume (a) the ratios $\sigma_{Xj}^2/\sigma_{Yj}^2$ lie in a fixed interval $[c,C]\subset(0,\infty)$, (b) $\kappa\sqrt p\to\infty$, and (c) $\max_j(\gamma_j^2/\sigma_{Xj}^2)/(p\kappa+p)\to0$.

**Theorem (Ye, Shao and Kang, 2021).** Under the hypotheses above the debiased estimator

$$
\hat\beta_{\mathrm{dIVW}}=\frac{\sum_j\hat\Gamma_j\hat\gamma_j\sigma_{Yj}^{-2}}{\sum_j(\hat\gamma_j^2-\sigma_{Xj}^2)\sigma_{Yj}^{-2}}
$$

is consistent for $\beta$, whereas the ordinary IVW estimator satisfies $\hat\beta_{\mathrm{IVW}}-\beta\,\frac{\sum_j\gamma_j^2\sigma_{Yj}^{-2}}{\sum_j(\gamma_j^2+\sigma_{Xj}^2)\sigma_{Yj}^{-2}}\to0$ in probability, an attenuation toward zero. The source also gives a standardized central limit theorem, not restated here.

## Depends on

None.

## Proof depends on

- [Inverse-variance-weighted estimator](../../mendelian-randomization/ivw.md)
- [Wald ratio identity](../../mendelian-randomization/covariance-div-covariance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Summary-data MR model with measurement error in exposure effects.
2. Bias of IVW and the debiased correction.
3. Consistency and CLT under many weak instruments.

## Sources

- [T. Ye, J. Shao and H. Kang, *Debiased inverse-variance weighted estimator in two-sample summary-data Mendelian randomization*, Annals of Statistics 49 (2021), 2079-2100](https://doi.org/10.1214/20-AOS2027)
