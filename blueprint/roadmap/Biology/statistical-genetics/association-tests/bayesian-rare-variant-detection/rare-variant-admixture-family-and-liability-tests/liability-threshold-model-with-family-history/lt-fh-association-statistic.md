# LT-FH association statistic

Let $g_1, \dots, g_N$ be genotype scores at a test SNP and $\hat\epsilon_1, \dots, \hat\epsilon_N$ the [posterior mean genetic liabilities](posterior-mean-genetic-liability.md) of the $N$ genotyped individuals. The LT-FH statistic is

$$T_{\mathrm{LT\text{-}FH}} = N\, r^2(g, \hat\epsilon),$$

where $r^2(g, \hat\epsilon) = (\overline{g\hat\epsilon} - \bar{\hat\epsilon}\,\bar g)^2 / \big((\overline{\hat\epsilon^2} - \bar{\hat\epsilon}^2)(\overline{g^2} - \bar g^2)\big)$ is the squared sample correlation of the $N$ pairs, the bars denoting means over the $N$ individuals, and $r^2 = 0$ when a sample variance vanishes.

## Sources

- M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price, "Liability threshold modeling of case-control status and family history of disease increases association power", Nature Genetics 52 (2020), 541–547, Results ("Overview of methods", "Simulations") and Methods ("LT-FH association statistic"), <https://doi.org/10.1038/s41588-020-0613-6>, PMCID: PMC7210076.
