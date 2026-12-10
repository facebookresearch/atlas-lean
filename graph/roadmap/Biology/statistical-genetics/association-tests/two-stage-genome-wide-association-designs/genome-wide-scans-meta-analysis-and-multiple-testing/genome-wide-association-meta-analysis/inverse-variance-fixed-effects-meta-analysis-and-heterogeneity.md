# Inverse-variance fixed-effects association test and the heterogeneity index

**Setting.** At one SNP $j$, studies $i = 1, \dots, N_j$ ($N_j \ge 1$) report strand-aligned allelic effect estimates $\beta_{ij}$ (log odds ratios for a binary trait), independent across studies, with known variances $V_{ij} = \operatorname{Var}(\beta_{ij}) > 0$; a study that does not report the SNP is left out. Under the fixed-effects model $\beta_{ij} \sim \mathcal{N}(\beta_j, V_{ij})$ with a common true effect $\beta_j$, let $\hat\beta_j = \sum_i \omega_{ij}\beta_{ij}$ be the average of the estimates with the [inverse-variance weights](../../../../../../Probability/hypothesis-testing/meta-analysis/inverse-variance-weights.md) $\omega_{ij} = V_{ij}^{-1}/\sum_{i'} V_{i'j}^{-1}$, and let $Q_j$ be [Cochran's heterogeneity statistic](../../../../../../Probability/hypothesis-testing/meta-analysis/cochran-q.md) of the $\beta_{ij}$ with variances $V_{ij}$.

**Association test.** The statistic

$$T_j = \hat\beta_j^2 \sum_i V_{ij}^{-1}$$

has exactly the $\chi^2_1$ law under $\beta_j = 0$.

**Heterogeneity index.** The index

$$I_j^2 = \max\!\left(0, \frac{Q_j - (N_j - 1)}{Q_j}\right) \qquad (Q_j > 0),$$

with $I_j^2 = 0$ when $Q_j = 0$.

## Remarks

The source's claims beyond the statement above.

On the statistic $T_j$ (Mägi and Morris 2010, Implementation, "Fixed-effects meta-analysis"): "Furthermore, the statistic $X_j^2 = B_j^2/V_j$ has an approximate $\chi^2$ distribution with one degree of freedom, and this provides the basis of a test of association of the trait with the $j$th SNP over all studies." The source's $X_j^2$ is the page's $T_j$.

On the index $I_j^2$ (Mägi and Morris 2010, Implementation, "Testing for heterogeneity between studies"): "An alternative statistic, $I_j^2 = [Q_j - (N_j - 1)]/Q_j$, quantifies the extent of heterogeneity in allelic effects across studies, over and over that expected by chance, and is more robust than $Q_j$ to variability in the number of studies included in the meta-analysis" ("over and over" as printed). The source defines $I^2$ without truncation; the truncation at $0$ is that of Higgins, Thompson, Deeks and Altman 2003, "Quantifying heterogeneity: a better approach": "Negative values of $I^2$ are put equal to zero so that $I^2$ lies between 0% and 100%."

## Proof sketch

By [Cochran's minimum-variance theorem](../../../../../../Probability/hypothesis-testing/meta-analysis/variance-inverse-variance-le.md), $\operatorname{Var}(\hat\beta_j) = (\sum_i V_{ij}^{-1})^{-1}$, and $\hat\beta_j$ is a linear combination of independent Gaussians with mean $\beta_j$; so under $\beta_j = 0$, $\hat\beta_j (\sum_i V_{ij}^{-1})^{1/2}$ is standard normal and $T_j \sim \chi^2_1$. Under homogeneity [Cochran's Q is $\chi^2_{N_j - 1}$](../../../../../../Probability/hypothesis-testing/meta-analysis/has-law-cochran-q.md), so $\mathbb{E}Q_j = N_j - 1$; $I^2$ therefore measures excess dispersion on a scale that does not grow with the number of studies, unlike the $p$-value of $Q$. In genome-wide meta-analysis software the per-study directions of effect are also reported to flag inconsistent signals.

## Depends on

- [Inverse-variance weights](../../../../../../Probability/hypothesis-testing/meta-analysis/inverse-variance-weights.md)
- [Cochran's heterogeneity statistic Q](../../../../../../Probability/hypothesis-testing/meta-analysis/cochran-q.md)

## Proof depends on

- [Cochran's minimum-variance theorem for weighted averages](../../../../../../Probability/hypothesis-testing/meta-analysis/variance-inverse-variance-le.md)

## Informally uses

- [Cochran's Q is chi-square under homogeneity](../../../../../../Probability/hypothesis-testing/meta-analysis/has-law-cochran-q.md)

## Sources

- R. Mägi and A. P. Morris, "GWAMA: software for genome-wide association meta-analysis", BMC Bioinformatics 11 (2010), 288, Implementation ("Fixed-effects meta-analysis" and "Testing for heterogeneity between studies"), <https://doi.org/10.1186/1471-2105-11-288>, PMCID PMC2893603.
- J. P. T. Higgins, S. G. Thompson, J. J. Deeks and D. G. Altman, "Measuring inconsistency in meta-analyses", BMJ 327 (7414) (2003), 557–560, "Quantifying heterogeneity: a better approach", <https://doi.org/10.1136/bmj.327.7414.557>, PMCID PMC192859.
