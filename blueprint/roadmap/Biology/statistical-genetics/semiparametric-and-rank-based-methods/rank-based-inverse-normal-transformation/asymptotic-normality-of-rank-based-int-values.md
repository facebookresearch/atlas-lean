# Asymptotic normality of rank-based INT values

This page concerns the rank-based inverse normal transformation of an independent sample of a continuous phenotype. It asks what the distribution of a transformed value approaches as the sample size grows.

Let $W_1, \dots, W_n$ be observations of a continuous phenotype, with $\operatorname{rank}(W_i) \in \{1, \dots, n\}$ (no ties), $\Phi$ the standard normal distribution function and $c \in [0, 1/2]$ an offset. The rank-based inverse normal transformation is

$$\mathrm{INT}(W_i) = \Phi^{-1}\!\left(\frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c}\right).$$

Let $F_W$ be the common continuous distribution function of the $W_i$, $F_W(w) = P(W_i \le w)$.

**Theorem.** If the $W_i$ are independent with a common continuous distribution function $F_W$, then $\mathrm{INT}(W_i)$ is asymptotically standard normal whatever $F_W$ is.

## Depends on

- [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Glivenko–Cantelli theorem](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md)
- [Rank-based inverse normal transform with offset](rank-based-inverse-normal-transform-with-offset.md)

## Expansion

Asymptotic normality combines the probability integral transform, the Glivenko–Cantelli theorem and continuity of $\Phi^{-1}$ on $(0,1)$.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3.
