# LT-FH association statistic

Let $g_1, \dots, g_N$ be genotype scores at a test SNP and $\hat\epsilon_1, \dots, \hat\epsilon_N$ the [posterior mean genetic liabilities](posterior-mean-genetic-liability.md) of the $N$ genotyped individuals. The LT-FH statistic is
$$T_{\mathrm{LT\text{-}FH}} = N\, r^2(g, \hat\epsilon),$$
where $r^2(g, \hat\epsilon) = (\overline{g\hat\epsilon} - \bar{\hat\epsilon}\,\bar g)^2 / \big((\overline{\hat\epsilon^2} - \bar{\hat\epsilon}^2)(\overline{g^2} - \bar g^2)\big)$ is the squared sample correlation of the $N$ pairs, the bars denoting means over the $N$ individuals, and $r^2 = 0$ when a sample variance vanishes.

## Remarks

The $\chi^2_1$ reference, the identity with the Gaussian regression score test and the reduction to the Cochran–Armitage statistic are stated in [LT-FH association statistic and reduction to case-control GWAS](lt-fh-stat-score-test-reduction.md).

## Expansion

With family history, $\hat\epsilon$ separates configurations that $z$ merges (controls with and without affected parents), which increased power in simulations by $55\%$ over the proxy-case method GWAX and more over GWAS at prevalence $5\%$ and $h^2 = 50\%$, while null calibration was unchanged (mean null $\chi^2 = 1.00$ for all methods). Because no genotype data enter $\hat\epsilon$, linkage disequilibrium between SNPs does not affect calibration. Raw LT-FH effect sizes are not on the liability scale but can be converted to the observed scale through the effective sample size.

Statement prerequisites:

- [Posterior mean genetic liability given case-control status and family history](posterior-mean-genetic-liability.md)
- [The Cochran–Armitage statistic is N r²](../../../cochran-armitage-trend-test/ca-stat-eq-mul-sample-corr-sq.md)

## Sources

- M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price, "Liability threshold modeling of case-control status and family history of disease increases association power", Nature Genetics 52 (2020), 541–547, Results ("Overview of methods", "Simulations") and Methods ("LT-FH association statistic"), <https://doi.org/10.1038/s41588-020-0613-6>, PMCID: PMC7210076.
