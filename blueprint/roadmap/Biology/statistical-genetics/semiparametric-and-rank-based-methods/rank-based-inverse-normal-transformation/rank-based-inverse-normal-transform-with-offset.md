# Rank-based inverse normal transform with offset

This page defines the rank-based inverse normal transformation of a sample of a continuous phenotype. The transformation maps each observation through its rank and an offset in the fractional ranks.

Let $W_1, \dots, W_n$ be observations of a continuous phenotype, with $\operatorname{rank}(W_i) \in \{1, \dots, n\}$ (no ties), $\Phi$ the standard normal distribution function and $c \in [0, 1/2]$ an offset.

**Definition.** The rank-based inverse normal transformation is

$$\mathrm{INT}(W_i) = \Phi^{-1}\!\left(\frac{\operatorname{rank}(W_i) - c}{n + 1 - 2c}\right),$$

conventionally with the Blom offset $c = 3/8$.

## Remarks

Different offsets give $Z$-scores that are nearly linear transformations of one another, so the choice of $c$ has little effect on association tests.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3, Equation (3).
