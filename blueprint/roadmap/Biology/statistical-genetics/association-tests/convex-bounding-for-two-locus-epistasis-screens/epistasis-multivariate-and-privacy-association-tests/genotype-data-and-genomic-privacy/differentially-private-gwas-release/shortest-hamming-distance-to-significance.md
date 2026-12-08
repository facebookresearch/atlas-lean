# Shortest Hamming distance to significance

This page answers how many single-case genotype changes are needed, at least, to make an insignificant case–control genotype table significant under the allelic test, when the control data and the group sizes are fixed.

Consider a biallelic SNP in a case–control study with $R$ cases, $S$ controls and $N = R + S$, where cases (controls) have $r_0, r_1, r_2$ ($s_0, s_1, s_2$) individuals with $0, 1, 2$ copies of the minor allele. With control data public and $R, S$ fixed, write $x = 2r_0 + r_1$ (major alleles among cases) and $n_{10} = 2s_0 + s_1$ (major alleles among controls); the **allelic test statistic** (the Cochran–Armitage trend test for an additive model, equal to Pearson's $\chi^2$ on the $2 \times 2$ allele table) of a table is then

$$Y_A(x) = \frac{2N\,(xS - n_{10}R)^2}{R\,S\,(x + n_{10})(2N - x - n_{10})},$$

and $Y_A(D)$ denotes its value at the table $D$. A **change** to the genotype table alters one case's genotype, i.e. moves $(r_0, r_1)$ by one of the six unit steps $(\pm 1, 0)$, $(0, \pm 1)$, $(+1, -1)$, $(-1, +1)$ within $r_0, r_1 \ge 0$, $r_0 + r_1 \le R$. For a significance threshold $c$, a table $D$ is **significant** if $Y_A(D) \ge c$ and **insignificant** if $Y_A(D) < c$, and the **shortest Hamming distance** of $D$ is the least number of changes that make $Y_A$ cross $c$.

For an insignificant table $D$, let $H_1$ be the number of changes that decrease $x$ (first decreasing $r_0$, then, once $r_0 = 0$, decreasing $r_1$) until the table becomes significant, and let $H_2$ be the number of changes that increase $x$ (first increasing $r_0$, then, once $r_0 + r_1 = R$, replacing a heterozygous case by a homozygous one, i.e. increasing $r_0$ and decreasing $r_1$, at each step) until it becomes significant; $H_1$ (respectively $H_2$) is $\infty$ when $Y_A$ never reaches $c$ along that direction. Let $d_1$ and $d_2$ be the least numbers of changes that take $D$ to the extreme tables with the smallest ($x = 0$) and largest ($x = 2R$) values of $x$.

**Definition of $d^-$.** For an insignificant table $D$, the distance to significance $d^-$ is the shortest Hamming distance of $D$ when some table with the given control data and case count is significant. When no such table is significant, so that no sequence of changes makes $Y_A$ reach $c$, we set $d^- = \min\{1 + d_1, 1 + d_2\}$.

**Proposition.** Let $D$ be an insignificant table ($Y_A(D) < c$), and suppose that some table with the given control data and case count is significant. Both directions must be tried: $d^- = \min\{H_1, H_2\}$, where a direction along which $Y_A$ never reaches $c$ contributes $\infty$.

## Depends on

- [Pearson's chi-squared statistic of a 2 × 2 table](../../../../../genomic-prediction-from-summary-statistics/pearson2x2.md)

## Proof depends on

- [Monotonicity of the allelic test statistic](monotonicity-of-the-allelic-test-statistic.md)

## Expansion

By monotonicity, $Y_A$ depends on the table only through $x$, decreases on $x < n_{10}R/S$ and increases on $x > n_{10}R/S$, so the shortest distance is found by walking along the $x$ axis, changing $x$ by $2$ per step through $r_0$ while possible and by $1$ per step otherwise. This costs $O(R)$ per SNP instead of a search over all change sequences.

## Sources

- F. Yu and Z. Ji, "Scalable privacy-preserving data sharing methodology for genome-wide association studies: an application to iDASH healthcare privacy protection challenge", BMC Medical Informatics and Decision Making 14 (Suppl 1) (2014), S3, Proposition 2, <https://doi.org/10.1186/1472-6947-14-S1-S3>, PMCID: PMC4290802.
