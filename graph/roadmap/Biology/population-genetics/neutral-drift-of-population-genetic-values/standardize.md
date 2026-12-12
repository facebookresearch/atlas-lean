# Standardized genetic values

For a real $(M - 1) \times (M - 1)$ matrix $\mathbf C$,
an additive variance $V_A$ and a vector $\mathbf Z' \in \mathbb R^{M - 1}$, the standardized
vector is $\mathbf X = \mathbf C^{-1} \mathbf Z' / \sqrt{2 V_A}$, where $\mathbf C^{-1}$ is
Mathlib's `C⁻¹`, the inverse matrix when `C` is invertible.

## Sources

- J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation", *PLoS Genetics* 10 (2014), e1004412, Equation (6).
