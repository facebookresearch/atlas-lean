# Vec-permutation construction of the age-by-stage projection matrix

Consider a population with $s$ stages and $\omega$ age classes, recorded as an $s \times \omega$ matrix $N = (n_{ij})$ (rows stages, columns ages), with population vector $\tilde n = \operatorname{vec} N \in \mathbb{R}^{s\omega}$ (stages grouped within ages). The **vec-permutation matrix** is $K = K_{s,\omega} = \sum_{i=1}^{s}\sum_{j=1}^{\omega} E_{ij} \otimes E_{ij}^{\top}$, where $E_{ij}$ is the $s\times\omega$ matrix unit.

The demographic input consists of: for each age $j$, an $s\times s$ matrix $U_j \ge 0$ of stage transitions and survival and an $s \times s$ fertility matrix $F_j \ge 0$; for each stage $i$, an $\omega\times\omega$ age-advancement matrix $D_i$ and an $\omega \times \omega$ matrix $H_i$ assigning offspring to age classes. Form the block-diagonal matrices

$$\mathbb{U} = \sum_{j=1}^{\omega} E_{jj} \otimes U_j, \quad \mathbb{F} = \sum_{j=1}^{\omega} E_{jj}\otimes F_j, \quad \mathbb{D} = \sum_{i=1}^{s} E_{ii}\otimes D_i, \quad \mathbb{H} = \sum_{i=1}^{s} E_{ii}\otimes H_i .$$

**Definition.** The age-by-stage projection matrices are

$$\tilde U = K^{\top}\mathbb{D}\,K\,\mathbb{U}, \qquad \tilde F = K^{\top}\mathbb{H}\,K\,\mathbb{F}, \qquad \tilde A = \tilde U + \tilde F,$$

and the population evolves as $\tilde n(t+1) = \tilde A\, \tilde n(t)$.

## Expansion

Reading $\tilde U$ from right to left: $\mathbb{U}$ applies the age-specific stage transitions within each age class; $K$ regroups the vector so that ages are listed within stages; $\mathbb{D}$ advances each stage's age distribution; $K^{\top}$ restores the original grouping. Fertility is handled in the same way, with $\mathbb{H}$ assigning newborns to age classes.

- [The vec-permutation matrix transposes and is orthogonal](vec-perm-spec.md): $\operatorname{vec}(N^{\top}) = K \operatorname{vec} N$ and $K^{\top} K = K K^{\top} = I$.
- [Block-Leslie form of the age-by-stage projection matrix](age-stage-projection-block-leslie.md), for unit age advancement with offspring in the first age class.
- [Age and stage marginals of the population vector](age-stage-marginals.md), from Roth's identity $\operatorname{vec}(R N C) = (C^{\top} \otimes R)\operatorname{vec} N$, which is Mathlib's `Matrix.kronecker_mulVec_vec`.

## Sources

- H. Caswell, C. de Vries, N. Hartemink, G. Roth, S. F. van Daalen, "Age × stage-classified demographic analysis: a comprehensive approach", Ecological Monographs 88(4) (2018) 560–584, Eqs. (1)–(4), (6)–(7), (10)–(14), and Boxes 1 and 2, <https://doi.org/10.1002/ecm.1306>, PMCID PMC6283253.
