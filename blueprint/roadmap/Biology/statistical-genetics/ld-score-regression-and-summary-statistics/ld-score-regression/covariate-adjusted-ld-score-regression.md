# Covariate-adjusted LD score regression (cov-LDSC)

Let $x_1, \dots, x_N \in \mathbb{R}^M$ be standardized genotype vectors of $N$ individuals at $M$ SNPs, with $X$ the $N \times M$ matrix of rows $x_i$, and let $C$ be an $N \times K$ matrix of column-centred covariates with rows $c_i$ (for example genotype principal components). Model phenotypes $y_i = x_i\beta + c_i \beta_{\mathrm{cov}} + \epsilon_i$ with $\epsilon_1, \dots, \epsilon_N \overset{\mathrm{iid}}{\sim} N(0, \sigma_e^2)$ and random effects $\beta \in \mathbb{R}^M$ of mean zero and $\mathrm{var}(\beta_j) = h_g^2/M$, and write $Y = (y_1, \dots, y_N)^{\mathsf T}$. Multiplying by $P = I - C(C^{\mathsf T} C)^{-1} C^{\mathsf T}$ gives

$$\tilde Y = \tilde X \beta + \tilde\epsilon, \qquad \tilde Y = PY,\ \tilde X = PX,\ \tilde\epsilon = P\epsilon.$$

cov-LDSC computes **covariate-adjusted in-sample LD scores** $\tilde\ell(j) = \sum_k \tilde R_{jk}^2$ from $\tilde X$ (or a random subsample of individuals), where $\tilde R_{jk}$ is the correlation between SNPs $j$ and $k$ in the covariate-adjusted genotypes, instead of taking LD scores from an external reference panel. As in [LD-score regression](integral-chi-sq-of-standardized.md), $h_g^2$ is then estimated by weighted regression of the association statistics on these LD scores with a block jackknife.

## Expansion

In a homogeneous population the adjusted LD is close to the unadjusted LD and a reference panel is adequate. In an admixed population, ancestry-correlated allele frequencies create long-range LD that the principal components partly remove, so neither unadjusted nor reference-panel LD matches $\tilde X$; in simulations unadjusted LDSC underestimated $h_g^2$ by 10–60% in admixed populations while cov-LDSC was accurate. Because LD scores are computed from genotyped SNPs, cov-LDSC targets the same estimand as GREML on genotyped SNPs rather than the common-variant heritability of reference-panel LDSC, and partitioned estimates are recommended only for annotations made of large contiguous regions such as gene sets.

Statement prerequisites:

- [LD score of a marker](ld-score.md)
- [Random-effects model of LD-score regression](model.md)

## Sources

- Y. Luo, X. Li, X. Wang, S. Gazal, J. M. Mercader et al., "Estimating heritability and its enrichment in tissue-specific gene sets in admixed populations", Human Molecular Genetics 30(16) (2021), Materials and Methods ("Mathematical framework of cov-LDSC", Equations 1–2), <https://doi.org/10.1093/hmg/ddab130>, PMCID: PMC8330913.
