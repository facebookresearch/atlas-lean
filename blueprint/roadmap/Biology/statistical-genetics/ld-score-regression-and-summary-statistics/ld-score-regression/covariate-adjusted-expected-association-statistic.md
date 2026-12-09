# Expected association statistic under covariate adjustment

In the [covariate-adjusted model of cov-LDSC](covariate-adjusted-ld-score-regression.md), with $\tilde X_j$ the $j$-th column of $\tilde X$, let $\tilde\chi_j^2 \approx (\tilde X_j^{\mathsf T} \tilde Y)^2/N$ be the association statistic of SNP $j$ computed from the covariate-adjusted genotypes and phenotypes, and $\tilde\ell(j)$ its covariate-adjusted in-sample LD score. Then the LD-score regression identity holds with both computed from $\tilde X$:

$$E[\tilde\chi_j^2] \approx 1 + Na + \frac{N h_g^2}{M}\, \tilde\ell(j),$$

where $a$ captures population structure and other confounding.

## Depends on

- [Covariate-adjusted LD score regression (cov-LDSC)](covariate-adjusted-ld-score-regression.md)

## Expansion

$P$ is the orthogonal projection onto the complement of the column space of $C$; it removes the covariate term exactly ($PC = 0$), so the projected model $\tilde Y = \tilde X \beta + \tilde\epsilon$ is again a linear polygenic model, now in projected genotypes, and the derivation of the [LD-score regression](integral-chi-sq-of-standardized.md) identity goes through with LD computed from $\tilde X$.

## Sources

- Y. Luo, X. Li, X. Wang, S. Gazal, J. M. Mercader et al., "Estimating heritability and its enrichment in tissue-specific gene sets in admixed populations", Human Molecular Genetics 30(16) (2021), Materials and Methods ("Mathematical framework of cov-LDSC", Equations 1–2), <https://doi.org/10.1093/hmg/ddab130>, PMCID: PMC8330913.
