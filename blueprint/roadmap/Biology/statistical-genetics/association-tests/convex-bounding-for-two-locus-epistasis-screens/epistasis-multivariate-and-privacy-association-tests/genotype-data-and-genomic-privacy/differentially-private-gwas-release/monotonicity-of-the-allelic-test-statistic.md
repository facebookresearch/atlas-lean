# Monotonicity of the allelic test statistic

This page concerns how the allelic test statistic of a case–control genotype table at one SNP varies with the number of major alleles among cases, when the control data and the numbers of cases and controls are held fixed.

Consider a biallelic SNP in a case–control study with $R$ cases, $S$ controls and $N = R + S$, where cases (controls) have $r_0, r_1, r_2$ ($s_0, s_1, s_2$) individuals with $0, 1, 2$ copies of the minor allele. The **allelic test statistic** (the Cochran–Armitage trend test for an additive model, equal to Pearson's $\chi^2$ on the $2 \times 2$ allele table) is

$$Y_A = \frac{2N\big[(2r_0 + r_1)S - (2s_0 + s_1)R\big]^2}{R\,S\,(2n_0 + n_1)(n_1 + 2n_2)}, \qquad n_g = r_g + s_g .$$

With control data public and $R, S$ fixed, write $x = 2r_0 + r_1$ (major alleles among cases) and $n_{10} = 2s_0 + s_1$ (major alleles among controls); then

$$Y_A(x) = \frac{2N\,(xS - n_{10}R)^2}{R\,S\,(x + n_{10})(2N - x - n_{10})}.$$

**Lemma.** $Y_A$ is increasing in $x$ when $xS - n_{10}R > 0$ and decreasing when $xS - n_{10}R < 0$.

## Depends on

- [Pearson's chi-squared statistic of a 2 × 2 table](../../../../../genomic-prediction-from-summary-statistics/pearson2x2.md)

## Proof depends on

None.

## Expansion

Monotonicity reduces the exact computation of the shortest Hamming distance from a search over all change sequences to walking along the $x$ axis, so the score costs $O(R)$ per SNP.

## Sources

- F. Yu and Z. Ji, "Scalable privacy-preserving data sharing methodology for genome-wide association studies: an application to iDASH healthcare privacy protection challenge", BMC Medical Informatics and Decision Making 14 (Suppl 1) (2014), S3, Lemma 1, <https://doi.org/10.1186/1472-6947-14-S1-S3>, PMCID: PMC4290802.
