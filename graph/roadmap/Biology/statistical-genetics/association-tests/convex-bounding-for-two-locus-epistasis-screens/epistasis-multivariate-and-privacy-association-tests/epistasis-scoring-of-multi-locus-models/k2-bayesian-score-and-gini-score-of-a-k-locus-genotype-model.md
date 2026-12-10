# K2 Bayesian score and Gini score of a k-locus genotype model

Let $L$ individuals be genotyped at biallelic SNPs coded $0, 1, 2$ and carry a phenotype with $J$ states ($J = 2$ for case–control). For a candidate set of $k$ SNPs, index the $I = 3^k$ joint genotype combinations by $i$, and let $n_{ij}$ be the number of individuals with combination $i$ and phenotype $j$, $n_i = \sum_j n_{ij}$.

**K2 score.** Model the SNPs as the parents of the phenotype node in a Bayesian network, with independent uniform Dirichlet priors on the conditional phenotype distribution for each genotype combination. The marginal likelihood of the data (Cooper–Herskovits) is

$$\mathrm{K2} = \prod_{i=1}^{I} \frac{(J-1)!}{(n_i + J - 1)!} \prod_{j=1}^{J} n_{ij}!.$$

**Gini score.** With $p_{ij} = n_{ij}/n_i$ and $P_i = n_i / L$, the weighted Gini impurity of the partition of individuals by genotype combination is

$$\mathrm{Gini} = \sum_{i=1}^{I} P_i \Big(1 - \sum_{j=1}^{J} p_{ij}^2\Big),$$

where a combination with $n_i = 0$ contributes $0$.

**G statistic.** For expected numbers $E_{ij}$ and observed numbers $O_{ij} = n_{ij}$ on the $I \times J$ table, the likelihood-ratio statistic is $G = 2\sum_{i,j} O_{ij} \ln(O_{ij}/E_{ij})$, with the terms $O_{ij} = 0$ omitted.

## Depends on

- [Dirichlet distribution](../../../../../../Probability/distributions/continuous/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)

## Proof depends on

None beyond the statement prerequisites; this page is a definition.

## Expansion

Integrating the multinomial likelihood $\prod_j \theta_{ij}^{n_{ij}}$ against a uniform Dirichlet density $(J-1)!$ on the simplex gives $(J-1)!\prod_j n_{ij}!/(n_i + J - 1)!$ for each genotype class, and classes are independent a priori, which yields the product.

## Remarks

The source's claims beyond the statement above. Introduction, "Outline": "Some two-locus models with highest K2-score are stored in harmony memory HM1, and some models with highest Gini-score are stored in HM2."

Methods, "G-test": "The expected number $E_{ij}$ of genotype frequency could be obtained according to Hardy-Weinberg principle [48]." and "If the $P$-value of the $G$-test statistic is smaller than a significance level $\alpha_0$, the alternative hypothesis is accepted, which means the $k$-combination of SNPs has a certain association with phenotype. In order to control false positive rate (Type I error rate), we adopt Bonferroni-corrected significance level $\alpha = \alpha_0/\binom{N}{k}$ to deal with multiple testing."

Methods, after Eq (7): "The degree of freedom $d$ ($d = (I-1)(J-1)$) is also modified as follow: For each $i$ ($i = 1,2,\cdots,I$) If $\sum_{i=1}^{I} O_{ij} < \varepsilon$, then the degree of freedom $d = d-1$. End"

The source is a published open-access article (PMC4807955).

## Sources

- S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu, "FHSA-SED: two-locus model detection for genome-wide association study with harmony search algorithm", PLoS ONE 11(3) (2016), e0150669, Methods, Eqs. (1), (2), (5)–(7), <https://doi.org/10.1371/journal.pone.0150669>, PMCID: PMC4807955.
- G. F. Cooper and E. Herskovits, "A Bayesian method for the induction of probabilistic networks from data", Machine Learning 9 (1992), 309–347, <https://doi.org/10.1007/BF00994110>.
