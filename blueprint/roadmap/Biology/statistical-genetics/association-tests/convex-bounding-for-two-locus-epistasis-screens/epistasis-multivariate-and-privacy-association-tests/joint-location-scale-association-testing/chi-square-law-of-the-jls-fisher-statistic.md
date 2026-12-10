# Chi-square law of the JLS-Fisher statistic

This page concerns the joint location-scale (JLS) test of association between one SNP and a normally distributed trait. The test combines the $p$-values of a regression test of the mean and of Levene's test of the variance by Fisher's method. The page asks which reference law gives the combined statistic its $p$-value under the joint null.

**Setting.** Observations $Y_i \sim N(\beta_0 + \beta_1 x_i, \sigma_{x_i}^2)$, $i = 1,\dots,n$, independent, with genotype $x_i \in \{0,1,2\}$, intercept $\beta_0$, genotype slope $\beta_1$ and trait variances $\sigma_0^2, \sigma_1^2, \sigma_2^2$ in the three genotype groups. Let $y_i$ be the observed value of $Y_i$, let $\bar x, \bar y$ be the sample means of the $x_i$ and the $y_i$, and let $S_{xy} = \sum_i (x_i-\bar x)(y_i-\bar y)$ and $S_{xx} = \sum_i (x_i-\bar x)^2$. The **location statistic** is the regression $t$-statistic

$$T_{\mathrm{L}} = \frac{\hat\beta_1}{S/\sqrt{S_{xx}}}, \quad \hat\beta_1 = \frac{S_{xy}}{S_{xx}},\quad \hat\beta_0 = \bar y - \hat\beta_1 \bar x,\quad S^2 = \frac{1}{n-2}\sum_i(y_i - \hat\beta_0 - \hat\beta_1x_i)^2,$$

and the **scale statistic** $T_{\mathrm{S}}$ is Levene's statistic for equality of the three genotype-group variances.

**Joint test.** Test $H_0^{\mathrm{joint}}: \beta_1 = 0$ and $\sigma_0 = \sigma_1 = \sigma_2$ against $H_1^{\mathrm{joint}}: \beta_1 \ne 0$ or some $\sigma_i \ne \sigma_j$. The location test is the test of $\beta_1 = 0$ based on $T_{\mathrm L}$, and $p_{\mathrm L}$ is its $p$-value. The scale test is the test of equal variances based on $T_{\mathrm S}$, and $p_{\mathrm S}$ is its $p$-value. This $p$-value comes from referring $T_{\mathrm S}$ to the $F$ distribution with $2$ and $n-3$ degrees of freedom, which is only an approximate null law of $T_{\mathrm S}$. Here $\log$ is the natural logarithm. Write $\chi^2_4$ for the chi-square distribution with four degrees of freedom.

**Theorem.** If, under $H_0^{\mathrm{joint}}$, $p_{\mathrm L}$ and $p_{\mathrm S}$ are independent and each is uniformly distributed on $[0,1]$, then

$$W_F = -2\big(\log p_{\mathrm L} + \log p_{\mathrm S}\big) \sim \chi^2_4 \quad \text{under } H_0^{\mathrm{joint}}.$$

For the regression $t$-test and Levene's test with its approximate $F$ calibration, $\chi^2_4$ is therefore an approximate reference law for $W_F$ under $H_0^{\mathrm{joint}}$, not an exact finite-sample law.

## Depends on

- [Chi-square distribution](../../../../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Fisher's method for combining p-values](../../../../../../Probability/hypothesis-testing/meta-analysis/has-law-fisher-statistic.md)
- [Independence of regression and Levene statistics under equal variances](independence-of-regression-and-levene-statistics.md)

## Expansion

Independent uniform $p$-values give $-2\log p \sim \chi^2_2$ each, hence $W_F \sim \chi^2_4$.

## Sources

- D. Soave, H. Corvol, N. Panjwani, J. Gong, W. Li, P.-Y. Boëlle, P. R. Durie, A. D. Paterson, J. M. Rommens, L. J. Strug, L. Sun, "A joint location-scale test improves power to detect associated SNPs, gene sets, and pathways", American Journal of Human Genetics 97(1) (2015) 125–138, Material and Methods, Joint Location-Scale Testing Procedure for Single-SNP Analysis, and Appendix A, step 4(a), <https://doi.org/10.1016/j.ajhg.2015.05.015>, PMCID PMC4572492.
