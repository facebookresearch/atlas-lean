# Shortest Hamming distance to insignificance

This page answers how many single-case genotype changes are needed, at least, to make a significant case–control genotype table insignificant under the allelic test, when the control data and the group sizes are fixed.

Consider a biallelic SNP in a case–control study with $R$ cases, $S$ controls and $N = R + S$, where cases (controls) have $r_0, r_1, r_2$ ($s_0, s_1, s_2$) individuals with $0, 1, 2$ copies of the minor allele. With control data public and $R, S$ fixed, write $x = 2r_0 + r_1$ (major alleles among cases) and $n_{10} = 2s_0 + s_1$ (major alleles among controls); the **allelic test statistic** (the Cochran–Armitage trend test for an additive model, equal to Pearson's $\chi^2$ on the $2 \times 2$ allele table) of a table is then

$$Y_A(x) = \frac{2N\,(xS - n_{10}R)^2}{R\,S\,(x + n_{10})(2N - x - n_{10})},$$

and $Y_A(D)$ denotes its value at the table $D$. A **change** to the genotype table alters one case's genotype, i.e. moves $(r_0, r_1)$ by one of the six unit steps $(\pm 1, 0)$, $(0, \pm 1)$, $(+1, -1)$, $(-1, +1)$ within $r_0, r_1 \ge 0$, $r_0 + r_1 \le R$. For a significance threshold $c$, a table $D$ is **significant** if $Y_A(D) \ge c$ and **insignificant** if $Y_A(D) < c$, and the **shortest Hamming distance** of $D$ is the least number of changes that make $Y_A$ cross $c$. The **null line** is $x = n_{10}R/S$, on which $Y_A = 0$. Write $d^+$ for the shortest Hamming distance of a significant table $D$.

**Proposition.** Let $D$ be a significant table ($Y_A(D) \ge c$), and count the changes along each of the two directions of the $x$ axis. Only the direction toward the null line can make the table insignificant (the other contributes $\infty$), and $d^+$ is the number of changes that move $x$ toward $n_{10}R/S$ until $Y_A$ drops below $c$.

## Depends on

- [Pearson's chi-squared statistic of a 2 × 2 table](../../../../../genomic-prediction-from-summary-statistics/pearson2x2.md)

## Proof depends on

- [Monotonicity of the allelic test statistic](monotonicity-of-the-allelic-test-statistic.md)

## Expansion

By monotonicity, $Y_A$ depends on the table only through $x$, decreases on $x < n_{10}R/S$ and increases on $x > n_{10}R/S$, so the shortest distance is found by walking along the $x$ axis toward the null line, changing $x$ by $2$ per step through $r_0$ while possible and by $1$ per step otherwise.

## Sources

- F. Yu and Z. Ji, "Scalable privacy-preserving data sharing methodology for genome-wide association studies: an application to iDASH healthcare privacy protection challenge", BMC Medical Informatics and Decision Making 14 (Suppl 1) (2014), S3, Proposition 3, <https://doi.org/10.1186/1472-6947-14-S1-S3>, PMCID: PMC4290802.
