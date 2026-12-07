# Exact neighbor distance in constant time

The neighbor mechanism for private SNP selection needs the neighbor distance of every SNP to a significance threshold, and exact computation is costly for hundreds of thousands of SNPs. This page writes that distance as an integer program with a convex relaxation. It asks how many arithmetic operations per SNP the computation takes.

**Allelic test statistic.** For one SNP in a case–control study, let $r_0, r_1, r_2$ (summing to $R$) and $s_0, s_1, s_2$ (summing to $S$) be the numbers of individuals in the two cohorts carrying $0, 1, 2$ copies of one allele, $N = R + S$, and $x = 2r_0 + r_1$, $y = 2s_0 + s_1$ the corresponding allele counts. The allelic test statistic is

$$Y(x, y) = \frac{2N\,(xS - yR)^2}{R\,S\,(x + y)(2N - x - y)} .$$

**Neighbor distance.** Fix a significance threshold $\omega$. The neighbor distance of the SNP is the minimum number of individuals whose genotypes must change (cohort sizes fixed) to move $Y$ across $\omega$.

**Integer program.** Let $\rho = (r_0, r_1, r_2, s_0, s_1, s_2)$ and $Y(\rho) = Y(x, y)$. For a candidate $\rho' = (r_0', r_1', r_2', s_0', s_1', s_2')$, let $x' = 2r_0' + r_1'$ and $y' = 2s_0' + s_1'$, and let $\operatorname{sgn}$ be the sign function. The neighbor distance is the integer program

$$\min_{\rho' \in \mathbb{Z}^6_{\ge 0}} \tfrac{1}{2}\lVert \rho - \rho' \rVert_1 \quad\text{s.t.}\quad
\textstyle\sum_{j} r_j' = R,\ \sum_j s_j' = S,\ \operatorname{sgn}\bigl(Y(\rho) - \omega\bigr)\bigl(Y(x', y') - \omega\bigr) \le 0 .$$

**Relaxation.** Its relaxation minimizes the separable piecewise-linear convex cost $g_1(x) + g_2(y)$ over real $0 \le x \le 2R$, $0 \le y \le 2S$ with $\operatorname{sgn}\bigl(Y(\rho) - \omega\bigr)\bigl(Y(x, y) - \omega\bigr) \le 0$, the region cut out by the conic $C$: $2N(xS - yR)^2 = RS\,\omega\,(x + y)(2N - x - y)$. Here

$$g_1(x) = \begin{cases} \frac{x - 2r_0 - r_1}{2} & 2r_0 + r_1 \le x \le 2R - r_1,\\ \frac{2r_0 + r_1 - x}{2} & r_1 \le x \le 2r_0 + r_1,\\ r_2 + x - 2(r_0 + r_2) - r_1 & 2R - r_1 \le x \le 2R,\\ r_0 + r_1 - x & \text{otherwise,} \end{cases}$$

and $g_2(y)$ is the same expression with $r_0, r_1, r_2, R, x$ replaced by $s_0, s_1, s_2, S, y$. The breakpoint lines of $g_1$ are $x \in \{2(r_0 + r_2) + r_1,\ 2r_0 + r_1,\ r_1,\ 0,\ 2R\}$, and those of $g_2$ are $y \in \{2(s_0 + s_2) + s_1,\ 2s_0 + s_1,\ s_1,\ 0,\ 2S\}$.

**Theorem.** The optimum of the relaxation lies at a point of the conic $C$ in $[0, 2R] \times [0, 2S]$ with tangent slope in $\{1/2, 1, 2\}$ or on a breakpoint line of $g_1$ or $g_2$, so the neighbor distance is found with a constant number of arithmetic operations per SNP (for $\omega \ge 2N/(2N - 1)$), followed by an integer rounding step.

## Depends on

None.

## Proof depends on

None.

## Expansion

The computational bottleneck of the neighbor mechanism, exact neighbor distances for hundreds of thousands of SNPs, disappears because the relaxed problem is convex in each coordinate and its minimizer can be enumerated from a fixed list of candidate points obtained in closed form with the quadratic formula.

## Sources

- S. Simmons, B. Berger, "Realizing privacy preserving genome-wide association studies",
  Bioinformatics 32 (2016) 1293-1300, Section 3.5, Algorithm 3 and Theorem 2,
  <https://doi.org/10.1093/bioinformatics/btw009> (PMC4848404).
