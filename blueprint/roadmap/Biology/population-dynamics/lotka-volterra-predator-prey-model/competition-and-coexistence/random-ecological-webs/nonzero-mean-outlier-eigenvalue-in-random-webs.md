# Outlier eigenvalue of random community matrices with nonzero mean interaction

When all interactions of a large random community matrix are mutualistic, or all competitive, the mean interaction is nonzero: one extreme real eigenvalue, equal to the expected row sum, separates from a circle containing the other eigenvalues, and a mutualistic matrix is stable only when that row sum is negative.

**Setting.** Let $M$ be an $S \times S$ community matrix with diagonal entries $-d$ ($d > 0$), in which each pair of species interacts with probability $C$, and let $\overline{M_{ij}}$ be the mean of the nonzero off-diagonal entries. In a *mutualistic* matrix every interacting pair has both entries positive, and in a *competitive* matrix both negative. Write $R = (S - 1) C \overline{M_{ij}} - d$ for the expected row sum.

**Theorem (Allesina and Tang).** For large $S$:

1. For a mutualistic matrix, there is an extreme real eigenvalue $\lambda^P = R$, the remaining eigenvalues lie in a circle centred at $(-d - C \overline{M_{ij}}, 0)$, and the matrix is stable exactly when $R < 0$.
2. For a competitive matrix, there is an extreme negative real eigenvalue, and the remaining eigenvalues lie in a circle centred at $(-d + C \overline{M_{ij}}, 0)$.

## Expansion

Derived here, and stated by no cited source: for the model with a common off-diagonal mean $\mathbb{E}[A_{ij}] = \mu \ne 0$, the expected matrix has the following spectrum, Hurwitz region and Rayleigh-quotient bound.

Let $M_S = -d I_S + A_S \in \mathbb{R}^{S \times S}$ ($S \ge 2$, $d > 0$) have $A_{ii} = 0$ and strictly nonzero off-diagonal mean $\mathbb{E}[A_{ij}] = \mu \in \mathbb{R} \setminus \{0\}$ for all $i \ne j$. Write the exact decomposition

$$M_S = -(d + \mu) I_S + \mu\, \mathbf{1}\mathbf{1}^\top + \tilde{A}_S,$$

where $\mathbf{1} = (1, \dots, 1)^\top \in \mathbb{R}^S$ and $\tilde{A}_S = A_S - \mathbb{E}[A_S]$ has zero mean on every entry.

1. **Exact spectrum of the expected community matrix:** The matrix $\bar{M}_S = \mathbb{E}[M_S]$, namely

    $$\bar{M}_S = -(d + \mu) I_S + \mu\, \mathbf{1}\mathbf{1}^\top,$$

    has exactly two distinct eigenvalues:
    - the simple **uniform-mode eigenvalue** $\lambda_{\mathrm{row}} = -d + (S - 1)\mu$ with eigenspace $\operatorname{span}(\mathbf{1})$;
    - the $(S - 1)$-fold **bulk center** $\lambda_{\mathrm{bulk}} = -(d + \mu)$ on the orthogonal complement $\mathbf{1}^\perp$.

2. **Hurwitz region of the mean matrix:** $\bar{M}_S$ is Hurwitz if and only if $-d < \mu < d / (S - 1)$. In particular, positive mean interaction (mutualism, $\mu > 0$) violates stability of $\bar{M}_S$ once $(S - 1)\mu \ge d$ (scaling as $O(1/S)$), whereas negative mean interaction (competition, $\mu < 0$) pushes $\lambda_{\mathrm{row}}$ left while shifting the bulk center right to $-d + |\mu|$.

3. **Numerical-abscissa bound on realizations:** For any realization $M_S$ with $\frac{1}{S}\mathbf{1}^\top \tilde{A}_S \mathbf{1} \ge -\varepsilon$, the Rayleigh quotient along $\mathbf{1} / \sqrt{S}$ gives $\max_{\|v\|=1} v^\top M_S v \ge -d + (S - 1)\mu - \varepsilon$.

## Depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)

## Proof depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)

## Sources

- S. Allesina and S. Tang, "Stability criteria for complex ecosystems", *Nature* 483 (2012), 205–208, main text, after the discussion of Table 1 (mutualistic and competitive matrices). <https://doi.org/10.1038/nature10832>
