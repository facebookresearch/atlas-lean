# Independence of regression and Levene statistics under equal variances

This page concerns a normal model in which a quantitative trait depends linearly on a biallelic genotype, with a variance that may depend on the genotype. It asks how the regression test of the genotype slope relates to Levene's test of equal genotype-group variances when the three group variances are equal.

**Setting.** Observations $Y_i \sim N(\beta_0 + \beta_1 x_i, \sigma_{x_i}^2)$, $i = 1,\dots,n$, independent, with genotype $x_i \in \{0,1,2\}$, intercept $\beta_0$, genotype slope $\beta_1$ and trait variances $\sigma_0^2, \sigma_1^2, \sigma_2^2$ in the three genotype groups. Let $y_i$ be the observed value of $Y_i$, let $\bar x, \bar y$ be the sample means of the $x_i$ and the $y_i$, and let $S_{xy} = \sum_i (x_i-\bar x)(y_i-\bar y)$ and $S_{xx} = \sum_i (x_i-\bar x)^2$. The **location statistic** is the regression $t$-statistic

$$T_{\mathrm{L}} = \frac{\hat\beta_1}{S/\sqrt{S_{xx}}}, \quad \hat\beta_1 = \frac{S_{xy}}{S_{xx}},\quad \hat\beta_0 = \bar y - \hat\beta_1 \bar x,\quad S^2 = \frac{1}{n-2}\sum_i(y_i - \hat\beta_0 - \hat\beta_1x_i)^2,$$

and the **scale statistic** $T_{\mathrm{S}}$ is Levene's statistic for equality of the three genotype-group variances. It is built from the within-group absolute deviations of the observations.

**Lemma.** If $\sigma_0^2 = \sigma_1^2 = \sigma_2^2$, then $T_{\mathrm L}$ and $T_{\mathrm S}$ are independent.

## Depends on

None.

## Proof depends on

- [Ancillary statistic](../../../../../../Probability/statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-ancillary.md)
- [Complete statistic](../../../../../../Probability/statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-complete-statistic.md)

## Expansion

Write $\sigma^2$ for the common variance. Under the homoscedastic null the model is a full-rank exponential family in $\theta = (\beta_1/\sigma^2, -1/(2\sigma^2), \beta_0/\sigma^2)$ with complete sufficient statistic $(\sum x_iy_i, \sum y_i^2, \sum y_i)$. Levene's statistic is built from within-group absolute deviations and is invariant to shifts within groups and to a common rescaling, so its distribution does not depend on $\theta$: it is ancillary. Basu's theorem makes it independent of the sufficient statistic, and $T_{\mathrm L}$ is a function of that statistic. The same argument applies with an ANOVA $F$ location test.

## Sources

- D. Soave, H. Corvol, N. Panjwani, J. Gong, W. Li, P.-Y. Boëlle, P. R. Durie, A. D. Paterson, J. M. Rommens, L. J. Strug, L. Sun, "A joint location-scale test improves power to detect associated SNPs, gene sets, and pathways", American Journal of Human Genetics 97(1) (2015) 125–138, Appendix A, Lemma 1, <https://doi.org/10.1016/j.ajhg.2015.05.015>, PMCID PMC4572492.
