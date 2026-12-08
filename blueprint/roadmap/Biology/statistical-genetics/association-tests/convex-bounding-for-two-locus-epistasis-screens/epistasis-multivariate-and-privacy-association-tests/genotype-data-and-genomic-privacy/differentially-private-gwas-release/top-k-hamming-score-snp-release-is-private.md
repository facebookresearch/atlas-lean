# Top-K Hamming score SNP release is private

This page concerns releasing $K$ SNPs of a case–control study by repeated sampling from the exponential mechanism with the Hamming distance score, and whether this release protects the privacy of the participants.

Consider $M$ candidate biallelic SNPs in a case–control study with $R$ cases, $S$ controls and $N = R + S$. At one SNP, cases (controls) have $r_0, r_1, r_2$ ($s_0, s_1, s_2$) individuals with $0, 1, 2$ copies of the minor allele. With control data public and $R, S$ fixed, write $x = 2r_0 + r_1$ (major alleles among cases) and $n_{10} = 2s_0 + s_1$ (major alleles among controls); the **allelic test statistic** (the Cochran–Armitage trend test for an additive model, equal to Pearson's $\chi^2$ on the $2 \times 2$ allele table) of a table $D$ is

$$Y_A(x) = \frac{2N\,(xS - n_{10}R)^2}{R\,S\,(x + n_{10})(2N - x - n_{10})}.$$

A **change** to the genotype table alters one case's genotype, and for a significance threshold $c$ the **shortest Hamming distance** of a table $D$ is the least number of changes that make $Y_A$ cross $c$. With $d^-$ the shortest Hamming distance of a table with $Y_A(D) < c$ (or, when no table with the given control data and case count reaches $c$, one more than the least number of changes to the nearer extreme table with $x = 0$ or $x = 2R$) and $d^+$ that of a table with $Y_A(D) \ge c$, the **Hamming distance score** is $h = -d^-$ if $Y_A(D) < c$ and $h = d^+ - 1$ if $Y_A(D) \ge c$; $h_i$ is the score of SNP $i$.

A randomized mechanism $\mathcal{M}$ is **$\varepsilon$-differentially private** if $\Pr(\mathcal{M}(D) \in A) \le e^{\varepsilon} \Pr(\mathcal{M}(D') \in A)$ for all sets $A$ and all databases $D, D'$ differing in one individual. In the release below, $q_i$ is the score of SNP $i$, $s$ is the sensitivity used for the score (the smallest upper bound on how much the score can change when one participant changes) and $\varepsilon$ is the privacy budget; a sampled SNP is removed before the next round.

**Theorem.** With the notation above, releasing $K$ SNPs by the exponential mechanism, sampling SNP $i$ with probability proportional to $\exp\big(\varepsilon\, q_i / (2Ks)\big)$ without replacement for $K$ rounds with $q_i = h_i$ and $s = 1$, is $\varepsilon$-differentially private.

## Depends on

- [Differential privacy](../../../../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)
- [Exponential mechanism](../../../../../../../ComputerScience/cryptography/laplace-and-exponential-mechanisms/exp-mechanism.md)
- [Pearson's chi-squared statistic of a 2 × 2 table](../../../../../genomic-prediction-from-summary-statistics/pearson2x2.md)
- [Hamming distance score has sensitivity 1](hamming-distance-score-has-sensitivity-1.md)

## Proof depends on

- [The exponential mechanism is differentially private](../../../../../../../ComputerScience/cryptography/laplace-and-exponential-mechanisms/exp-mechanism-differentially-private.md)
- [Hamming distance score has sensitivity 1](hamming-distance-score-has-sensitivity-1.md)

## Expansion

The exponential mechanism's guarantee scales with the sensitivity of the score, so the exact sensitivity $1$ of the Hamming distance score lets the release use $s = 1$. Utility is measured by the overlap between the released and true top-$K$ sets.

## Sources

- F. Yu and Z. Ji, "Scalable privacy-preserving data sharing methodology for genome-wide association studies: an application to iDASH healthcare privacy protection challenge", BMC Medical Informatics and Decision Making 14 (Suppl 1) (2014), S3, Algorithm 2, <https://doi.org/10.1186/1472-6947-14-S1-S3>, PMCID: PMC4290802.
