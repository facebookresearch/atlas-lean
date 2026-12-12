# Outlier eigenvalue of random community matrices with nonzero mean interaction

When all interactions of a large random community matrix are mutualistic, or all competitive, the mean interaction is nonzero: one extreme real eigenvalue, equal to the expected row sum, separates from the other eigenvalues, which for $C = 1$ lie in a circle, and a mutualistic matrix is stable only when that row sum is negative.

**Setting.** Let $M$ be an $S \times S$ community matrix with diagonal entries $-d$ ($d > 0$) in which each pair of species interacts with probability $C$. In a *mutualistic* matrix both entries of an interacting pair are drawn independently from the half-normal distribution $|N(0, \sigma^2)|$, and in a *competitive* matrix from $-|N(0, \sigma^2)|$; write $\overline{M_{ij}} = \sigma \sqrt{2/\pi}$ for the mean magnitude of the nonzero entries.

**Theorem (Allesina and Tang).** For large $S$:

1. For a mutualistic matrix there is an extreme real eigenvalue $\lambda^P = R$, where $R = (S - 1) C \overline{M_{ij}} - d$ is the expected row sum; for $C = 1$ the remaining eigenvalues lie in a circle centred at $(-d - C \overline{M_{ij}}, 0)$; the matrix is stable exactly when $R < 0$.
2. For a competitive matrix there is an extreme negative real eigenvalue $\lambda^N = R = -(S - 1) C \overline{M_{ij}} - d$ (the expected row sum); for $C = 1$ the remaining eigenvalues lie in a circle centred at $(-d + C \overline{M_{ij}}, 0)$.

## Depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)

## Proof depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)

## Sources

- S. Allesina and S. Tang, "Stability criteria for complex ecosystems", *Nature* 483 (2012), 205–208, main text, after the discussion of Table 1 (mutualistic and competitive matrices). <https://doi.org/10.1038/nature10832>
