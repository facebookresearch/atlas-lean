# Rank-based INT fractional ranks lie in (0, 1)

This page concerns the fractional ranks used by the rank-based inverse normal transformation with an offset. It asks where these fractional ranks lie, and so whether the transformed values are finite.

Let $W_1, \dots, W_n$ be observations of a continuous phenotype, with $\operatorname{rank}(W_i) \in \{1, \dots, n\}$ (no ties), $\Phi$ the standard normal distribution function and $c \in [0, 1/2]$ an offset. The rank-based inverse normal transformation is

$$\mathrm{INT}(W_i) = \Phi^{-1}\!\left(\frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c}\right).$$

For a rank $r \in \{1, \dots, n\}$, its fractional rank is $(r - c)/(n + 1 - 2c)$.

**Lemma.** For every $c \in [0, 1/2]$ the fractional ranks $(r - c)/(n + 1 - 2c)$, $r = 1, \dots, n$, lie strictly in $(0, 1)$, so all transformed values are finite.

## Expansion

For $r = 1$ the fractional rank is $(1-c)/(n+1-2c) > 0$, and for $r = n$ it is $(n-c)/(n+1-2c) < 1$ because $c < 1$.

## Depends on

- [Rank-based inverse normal transform with offset](rank-based-inverse-normal-transform-with-offset.md)

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3.
