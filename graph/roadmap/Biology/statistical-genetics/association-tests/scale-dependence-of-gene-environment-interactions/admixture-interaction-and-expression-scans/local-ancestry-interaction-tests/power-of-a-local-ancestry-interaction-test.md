# Null law of the local-ancestry interaction test

**Model.** Let two unlinked loci in a two-way admixed population carry causal variants $G_1, G_2$ (standardized genotypes) that act on a quantitative trait with main effects and an interaction,

$$Y = \beta_{G_1} G_1 + \beta_{G_2} G_2 + \beta_{\mathrm{int}G}\, G_1 G_2 + \varepsilon .$$

Let $L_1, L_2 \in \{0, 1, 2\}$ be the local ancestries (number of chromosomes of a given ancestry) at the segments containing $G_1$ and $G_2$, and consider the one-degree-of-freedom Wald test of $\beta_{\mathrm{int}L}$ in

$$Y = \beta_{L_1} L_1 + \beta_{L_2} L_2 + \beta_{\mathrm{int}L}\, L_1 L_2 + \varepsilon' .$$

**Statement** (Aschard, Gusev, Brown and Pasaniuc 2015, Methods, "A single major causal SNP per segment", eqs. (3) and (4); the paragraph after eq. (4) gives the null of no association for both tests). Let the data be $N$ independent copies of $(Y, G_1, G_2, L_1, L_2)$, where the two loci are independent, neither $L_1$ nor $L_2$ is almost surely constant, and $\varepsilon$ is independent of $(G_1, G_2, L_1, L_2)$ with mean $0$ and finite positive variance. Both least-squares fits include an intercept. Each Wald statistic below is the squared least-squares estimate of the coefficient divided by its usual least-squares variance estimate. As $N \to \infty$:

- if $\beta_{\mathrm{int}G} = 0$, the Wald statistic for $\beta_{\mathrm{int}G} = 0$ in the first regression converges in law to $\chi^2_1$;
- under the null of no association, $\beta_{G_1} = \beta_{G_2} = \beta_{\mathrm{int}G} = 0$ (so that $Y = \varepsilon$), the Wald statistic for $\beta_{\mathrm{int}L} = 0$ in the second regression converges in law to $\chi^2_1$ (the paragraph after eq. (4)).

So each test at level $\alpha$ rejects when its statistic exceeds the upper quantile $\chi^2_{1, 1 - \alpha, 0}$. For each fixed null distribution, the rejection probability tends to $\alpha$.

## Depends on

- [Asymptotic normality of ordinary least squares](../../../../../../Probability/linear-models-multivariate/asymptotic-normality-of-ols-with-i-i-d-rows/tendsto-in-distribution-sqrt-mul-ols-seq.md): the normal limit of the least-squares estimates behind each Wald statistic
- [Chi-square distribution](../../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Remarks

The source's claims beyond the statement above. For its analytical power comparison (Methods, "Genetic model" and "A single major causal SNP per segment", eqs. (5)–(8)), the source works with standardized causal genotypes at two independent loci, one major causal variant per segment, no main effects ($\beta_{G_1}=\beta_{G_2}=0$) and residual noise scaled so that the interaction explains $1\%$ of the variance of $Y$. It assigns to the tests of the true interaction, of the local-ancestry interaction and of an interaction between tag SNPs $G_1^*, G_2^*$ the working non-centrality values

$$S_S = N \rho^2(Y, G_1 G_2), \qquad S_L = S_S\, \rho_{LC}^2, \qquad S_G = S_S\, \rho_{GC}^2,$$

where $N$ is the number of individuals, $\rho$ is ordinary correlation, $\rho_{LC}^2=\rho^2(G_1G_2,L_1L_2)$ and $\rho_{GC}^2=\rho^2(G_1G_2,G_1^*G_2^*)$, and the interaction terms $G_1G_2$, $L_1L_2$ and $G_1^*G_2^*$ are raw, uncentred products. For its power comparison, the source inserts these working values into the noncentral chi-square power formula

$$\mathrm{Power} = 1 - F\!\left(\chi^2_{1, 1 - \alpha, 0}\ \middle|\ 1,\ S_\cdot\right),$$

with $F(\cdot \mid d, S)$ the non-central chi-square distribution function with $d$ degrees of freedom and non-centrality $S$, and compares the three strategies at thresholds $\alpha / \binom{n_S}{2}$, $\alpha / \binom{n_L}{2}$ and $\alpha / \binom{n_G}{2}$, with $n_S$ sequence variants, $n_L \approx 10^3$ ancestry segments and $n_G$ genotyped or imputed SNPs. In this comparison it reports that the ancestry test beats the test on the true causal variants only for $\rho_{LC} > 0.7$, and beats the GWAS test even with genotyped causal variants for $\rho_{LC} > 0.8$ (Results, Fig. 2). With several causal variants per segment, it finds that the ancestry test gains power as their number grows, notably when their coded alleles act in the same direction (Results, "Multiple causal SNPs per segment", Figs. 3 and 4).

## Sources

- H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, "Leveraging local ancestry to detect gene-gene interactions in genome-wide data", BMC Genetics 16 (2015), 124, Methods ("Genetic model", "A single major causal SNP per segment", "Multiple causal SNPs per segment"), eqs. (1)–(8); Results, Fig. 2 and "Multiple causal SNPs per segment", Figs. 3 and 4, <https://doi.org/10.1186/s12863-015-0283-z>, PMCID PMC4619349.
