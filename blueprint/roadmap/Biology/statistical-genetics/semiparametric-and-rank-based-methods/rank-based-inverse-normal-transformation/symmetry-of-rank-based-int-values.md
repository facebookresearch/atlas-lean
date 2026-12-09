# Symmetry of rank-based INT values

This page concerns the rank-based inverse normal transformation with an offset. It asks how the transformed values for opposite ranks relate, and what the sum of the transformed sample is.

Let $W_1, \dots, W_n$ be observations of a continuous phenotype, with $\operatorname{rank}(W_i) \in \{1, \dots, n\}$ (no ties), $\Phi$ the standard normal distribution function and $c \in [0, 1/2]$ an offset. The rank-based inverse normal transformation is

$$\mathrm{INT}(W_i) = \Phi^{-1}\!\left(\frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c}\right).$$

The value for rank $r \in \{1, \dots, n\}$ is $\Phi^{-1}\!\left(\frac{r - c}{n + 1 - 2c}\right)$.

**Lemma.** The transformed sample is symmetric: the values for ranks $r$ and $n + 1 - r$ are negatives of each other, so $\sum_i \mathrm{INT}(W_i) = 0$.

## Expansion

Symmetry holds since $\frac{(n+1-r) - c}{n+1-2c} = 1 - \frac{r - c}{n+1-2c}$ and $\Phi^{-1}(1-u) = -\Phi^{-1}(u)$.

## Depends on

- [Rank-based inverse normal transform with offset](rank-based-inverse-normal-transform-with-offset.md)

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3.
