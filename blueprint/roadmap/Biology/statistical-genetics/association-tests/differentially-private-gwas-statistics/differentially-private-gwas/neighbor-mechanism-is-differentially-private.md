# Neighbor mechanism is differentially private

In a case–control genome-wide association study, one wants to release the SNPs most associated with the disease without revealing any participant. This page concerns the neighbor mechanism, which picks SNPs at random with weights built from their neighbor distance to a significance threshold. It asks whether its output is differentially private.

**Differential privacy.** Two genotype databases are neighbours if they differ in one individual. A randomized function $F$ is $\epsilon$-differentially private if for all neighbouring $D, D'$ and all measurable sets $S$,

$$\Pr(F(D) \in S) \le e^{\epsilon} \Pr(F(D') \in S).$$

**Allelic test statistic.** For one SNP in a case–control study, let $r_0, r_1, r_2$ (summing to $R$) and $s_0, s_1, s_2$ (summing to $S$) be the numbers of individuals in the two cohorts carrying $0, 1, 2$ copies of one allele, $N = R + S$, and $x = 2r_0 + r_1$, $y = 2s_0 + s_1$ the corresponding allele counts. The allelic test statistic is

$$Y(x, y) = \frac{2N\,(xS - yR)^2}{R\,S\,(x + y)(2N - x - y)} .$$

Write $Y_i$ for the allelic test statistic of SNP $i$.

**Neighbor distance.** Fix a significance threshold $\omega$. Let $d$ be the minimum number of individuals whose genotypes must change (cohort sizes fixed) to move $Y_i$ across $\omega$. The neighbor distance $d_i$ of SNP $i$ is $d$, taken positive, for SNPs above $\omega$, and $1 - d$ for SNPs below it.

**Theorem.** Let $\epsilon > 0$ and let $m$ be the number of SNPs to release. Sample $m$ SNPs without replacement with probabilities proportional to $\exp\bigl(\epsilon\, d_i/(2m)\bigr)$; the output is $\epsilon$-differentially private.

## Depends on

- [Differential privacy](../../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)

## Proof depends on

- [The exponential mechanism is differentially private](../../../../../ComputerScience/cryptography/laplace-and-exponential-mechanisms/exp-mechanism-differentially-private.md)
- [Adaptive composition of pure differential privacy](../../../../../ComputerScience/cryptography/differential-privacy/comp-prod.md)

## Expansion

The selection step is an exponential mechanism with score $d_i$: changing one individual changes each neighbor distance by at most one, so each draw is $\epsilon/m$-private and $m$ draws compose to $\epsilon$. Using neighbor distances rather than noisy test statistics ties the score to the quantity that matters for privacy, how many participants would have to differ to change a SNP's significance, and makes strongly associated SNPs very likely to be returned.

## Sources

- S. Simmons, B. Berger, "Realizing privacy preserving genome-wide association studies",
  Bioinformatics 32 (2016) 1293-1300, Section 3.3, Algorithm 1,
  <https://doi.org/10.1093/bioinformatics/btw009> (PMC4848404).
