# Hamming distance score has sensitivity 1

This page concerns the Hamming distance score of a SNP's genotype table, a signed count of genotype changes to the significance boundary, and how much this score can move when one participant of the study changes.

Consider a biallelic SNP in a case–control study with $R$ cases, $S$ controls and $N = R + S$, where cases (controls) have $r_0, r_1, r_2$ ($s_0, s_1, s_2$) individuals with $0, 1, 2$ copies of the minor allele. With control data public and $R, S$ fixed, write $x = 2r_0 + r_1$ (major alleles among cases) and $n_{10} = 2s_0 + s_1$ (major alleles among controls); the **allelic test statistic** (the Cochran–Armitage trend test for an additive model, equal to Pearson's $\chi^2$ on the $2 \times 2$ allele table) of a table is then

$$Y_A(x) = \frac{2N\,(xS - n_{10}R)^2}{R\,S\,(x + n_{10})(2N - x - n_{10})},$$

and $Y_A(D)$ denotes its value at the table $D$. A **change** to the genotype table alters one case's genotype, i.e. moves $(r_0, r_1)$ by one of the six unit steps $(\pm 1, 0)$, $(0, \pm 1)$, $(+1, -1)$, $(-1, +1)$ within $r_0, r_1 \ge 0$, $r_0 + r_1 \le R$. For a significance threshold $c$, the **shortest Hamming distance** of a table $D$ is the least number of changes that make $Y_A$ cross $c$.

For a table with $Y_A(D) < c$, $d^-$ is its shortest Hamming distance when some table with the given control data and case count has $Y_A \ge c$; when no such table exists, $d^- = \min\{1 + d_1, 1 + d_2\}$, where $d_1$ and $d_2$ are the least numbers of changes that take $D$ to the extreme tables with $x = 0$ and $x = 2R$. For a table with $Y_A(D) \ge c$, $d^+$ is its shortest Hamming distance. The **Hamming distance score** is $h = -d^-$ if $Y_A(D) < c$ and $h = d^+ - 1$ if $Y_A(D) \ge c$. The **sensitivity** of a score is the smallest upper bound on how much it can change when one participant of the database changes.

**Corollary.** The Hamming distance score has sensitivity $1$: changing one participant changes $h$ by at most $1$.

## Depends on

- [Pearson's chi-squared statistic of a 2 × 2 table](../../../../../genomic-prediction-from-summary-statistics/pearson2x2.md)

## Proof depends on

- [Shortest Hamming distance to significance](shortest-hamming-distance-to-significance.md)
- [Shortest Hamming distance to insignificance](shortest-hamming-distance-to-insignificance.md)

## Expansion

The $\chi^2$ statistic has a data-dependent sensitivity bound, whereas an exact shortest Hamming distance has sensitivity $1$ by construction, which earlier approximate implementations lost.

## Sources

- F. Yu and Z. Ji, "Scalable privacy-preserving data sharing methodology for genome-wide association studies: an application to iDASH healthcare privacy protection challenge", BMC Medical Informatics and Decision Making 14 (Suppl 1) (2014), S3, Corollary 4, <https://doi.org/10.1186/1472-6947-14-S1-S3>, PMCID: PMC4290802.
