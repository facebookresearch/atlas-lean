# Power of a local-ancestry interaction test

**Model.** Let two unlinked loci in a two-way admixed population carry causal variants $G_1, G_2$ (standardized genotypes) that act on a quantitative trait with main effects and an interaction,

$$Y = \beta_{G_1} G_1 + \beta_{G_2} G_2 + \beta_{\mathrm{int}G}\, G_1 G_2 + \varepsilon .$$

Let $L_1, L_2 \in \{0, 1, 2\}$ be the local ancestries (number of chromosomes of a given ancestry) at the segments containing $G_1$ and $G_2$, and consider the one-degree-of-freedom Wald test of $\beta_{\mathrm{int}L}$ in

$$Y = \beta_{L_1} L_1 + \beta_{L_2} L_2 + \beta_{\mathrm{int}L}\, L_1 L_2 + \varepsilon' .$$

**Statement** (Aschard, Gusev, Brown and Pasaniuc 2015, Methods, eqs. (1)–(4)). In the large-sample Wald approximation, the one-degree-of-freedom Wald statistic for $\beta_{\mathrm{int}L} = 0$ in the second regression, and likewise the one for $\beta_{\mathrm{int}G} = 0$ in the first, has null law $\chi^2_1$, so the test at level $\alpha$ rejects when the statistic exceeds the upper quantile $\chi^2_{1, 1 - \alpha, 0}$.

## Depends on

- [Wald's test](../../../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-wald-statistic.md): the $\chi^2_1$ null of each Wald statistic
- [Chi-square distribution](../../../../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Remarks

The source's claims beyond the statement above. For its analytical power comparison (Methods, "Genetic model" and "A single major causal SNP per segment", eqs. (5)–(8)), the source works with standardized causal genotypes at two independent loci, one major causal variant per segment, no main effects ($\beta_{G_1}=\beta_{G_2}=0$) and residual noise scaled so that the interaction explains $1\%$ of the variance of $Y$. It assigns to the tests of the true interaction, of the local-ancestry interaction and of an interaction between tag SNPs $G_1^*, G_2^*$ the working non-centrality values

$$S_S = N \rho^2(Y, G_1 G_2), \qquad S_L = S_S\, \rho_{LC}^2, \qquad S_G = S_S\, \rho_{GC}^2,$$

where $N$ is the number of individuals, $\rho$ is ordinary correlation, $\rho_{LC}^2=\rho^2(G_1G_2,L_1L_2)$ and $\rho_{GC}^2=\rho^2(G_1G_2,G_1^*G_2^*)$, and the interaction terms $G_1G_2$, $L_1L_2$ and $G_1^*G_2^*$ are raw, uncentred products. These are working values, not the leading-order noncentralities of the Wald tests above, which adjust for the main terms of their regressions. For its power comparison, the source inserts these working values into the noncentral chi-square power formula

$$\mathrm{Power} = 1 - F\!\left(\chi^2_{1, 1 - \alpha, 0}\ \middle|\ 1,\ S_\cdot\right),$$

with $F(\cdot \mid d, S)$ the non-central chi-square distribution function with $d$ degrees of freedom and non-centrality $S$, and compares the three strategies at thresholds $\alpha / \binom{n_S}{2}$, $\alpha / \binom{n_L}{2}$ and $\alpha / \binom{n_G}{2}$, with $n_S$ sequence variants, $n_L \approx 10^3$ ancestry segments and $n_G$ genotyped or imputed SNPs. In this comparison it reports that the ancestry test beats the test on the true causal variants only for $\rho_{LC} > 0.7$, and beats the GWAS test even with genotyped causal variants for $\rho_{LC} > 0.8$ (Results, Fig. 2). With several causal variants per segment, it finds that the ancestry test gains power as their number grows, notably when their coded alleles act in the same direction (Results, "Multiple causal SNPs per segment", Figs. 3 and 4).

## Sources

- H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, "Leveraging local ancestry to detect gene-gene interactions in genome-wide data", BMC Genetics 16 (2015), 124, Methods ("Genetic model", "A single major causal SNP per segment", "Multiple causal SNPs per segment"), eqs. (1)–(8); Results, Fig. 2 and "Multiple causal SNPs per segment", Figs. 3 and 4, <https://doi.org/10.1186/s12863-015-0283-z>, PMCID PMC4619349.
