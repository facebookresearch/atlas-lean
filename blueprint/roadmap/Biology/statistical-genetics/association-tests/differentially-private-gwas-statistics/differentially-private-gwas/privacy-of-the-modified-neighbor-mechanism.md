# Privacy of the modified neighbor mechanism

With a fixed significance threshold, the neighbor mechanism can favour a different ordering of SNPs than the allelic test statistic. This page concerns the modified neighbor mechanism, which first chooses the threshold privately from the data and then selects SNPs. It asks what total privacy this two-step mechanism guarantees.

**Differential privacy.** Two genotype databases are neighbours if they differ in one individual. A randomized function $F$ is $\epsilon$-differentially private if for all neighbouring $D, D'$ and all measurable sets $S$,

$$\Pr(F(D) \in S) \le e^{\epsilon} \Pr(F(D') \in S).$$

The Laplace mechanism releases $f(D) + \mathrm{Lap}_k(\Delta f/\epsilon)$, where $\Delta f = \max_{D, D' \text{ neighbors}} \lVert f(D) - f(D') \rVert_1$ is the $\ell_1$ sensitivity and $\mathrm{Lap}_k(\lambda)$ has density proportional to $e^{-\lVert x \rVert_1/\lambda}$.

**Allelic test statistic.** For one SNP in a case–control study, let $r_0, r_1, r_2$ (summing to $R$) and $s_0, s_1, s_2$ (summing to $S$) be the numbers of individuals in the two cohorts carrying $0, 1, 2$ copies of one allele, $N = R + S$, and $x = 2r_0 + r_1$, $y = 2s_0 + s_1$ the corresponding allele counts. The allelic test statistic is

$$Y(x, y) = \frac{2N\,(xS - yR)^2}{R\,S\,(x + y)(2N - x - y)} .$$

The score $Y_i$ of SNP $i$ is its allelic test statistic.

**Neighbor mechanism.** Given a threshold $\omega$, let $d$ be the minimum number of individuals whose genotypes must change (cohort sizes fixed) to move $Y_i$ across $\omega$. The neighbor distance $d_i$ of SNP $i$ is $d$ for SNPs above $\omega$ and $1 - d$ for SNPs below it. To release $m$ SNPs with privacy parameter $\epsilon$, the neighbor mechanism samples $m$ SNPs without replacement with probabilities proportional to $\exp\bigl(\epsilon\, d_i/(2m)\bigr)$.

**Modified neighbor mechanism.** Given $\epsilon_1, \epsilon_2 > 0$ and $m$, let $\omega$ be the midpoint between the $m$-th and $(m+1)$-st largest scores $Y_i$. Let $\omega_{\mathrm{dp}}$ be an $\epsilon_1$-differentially private estimate of $\omega$ obtained with the Laplace mechanism. Then run the neighbor mechanism with $\epsilon = \epsilon_2$ and threshold $\omega_{\mathrm{dp}}$.

**Theorem.** In the modified mechanism, a budget $\epsilon_1$ is spent on a Laplace-noised estimate of the threshold (the midpoint between the $m$-th and $(m+1)$-st largest scores) and $\epsilon_2$ on the selection, for total privacy $\epsilon_1 + \epsilon_2$; that is, its output is $(\epsilon_1 + \epsilon_2)$-differentially private.

## Depends on

- [Differential privacy](../../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)
- [The Laplace mechanism for vector-valued queries](../../../../../ComputerScience/cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-pi-differentially-priv.md)
- [Neighbor mechanism is differentially private](neighbor-mechanism-is-differentially-private.md)

## Proof depends on

- [The Laplace mechanism is differentially private](the-laplace-mechanism-is-differentially-private.md)
- [Neighbor mechanism is differentially private](neighbor-mechanism-is-differentially-private.md)
- [Adaptive composition of pure differential privacy](../../../../../ComputerScience/cryptography/differential-privacy/comp-prod.md)

## Sources

- S. Simmons, B. Berger, "Realizing privacy preserving genome-wide association studies",
  Bioinformatics 32 (2016) 1293-1300, Section 3.4, Algorithm 2,
  <https://doi.org/10.1093/bioinformatics/btw009> (PMC4848404).
