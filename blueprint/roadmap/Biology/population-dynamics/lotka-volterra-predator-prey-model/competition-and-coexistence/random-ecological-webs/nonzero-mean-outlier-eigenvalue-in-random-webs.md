# Mean-interaction rank-one shift and uniform-mode instability

When off-diagonal entries of a random community matrix $M_S = -d I_S + A_S$ have nonzero mean $\mu \ne 0$, the expected community matrix $\bar{M}_S = -(d + \mu) I_S + \mu \mathbf{1}\mathbf{1}^\top$ splits into a simple uniform-mode eigenvalue $-d + (S - 1)\mu$ and an $(S - 1)$-fold bulk center $-(d + \mu)$, causing mutualistic mean stability to fail at $O(1/S)$.

**Setting.** Let $M_S = -d I_S + A_S \in \mathbb{R}^{S \times S}$ ($S \ge 2$, $d > 0$) have $A_{ii} = 0$ and strictly nonzero off-diagonal mean $\mathbb{E}[A_{ij}] = \mu \in \mathbb{R} \setminus \{0\}$ for all $i \ne j$. Write the exact decomposition

$$M_S = -(d + \mu) I_S + \mu\, \mathbf{1}\mathbf{1}^\top + \tilde{A}_S,$$

where $\mathbf{1} = (1, \dots, 1)^\top \in \mathbb{R}^S$ and $\tilde{A}_S = A_S - \mathbb{E}[A_S]$ has zero mean on every entry.

**Theorem (Mean-matrix spectrum and Rayleigh-quotient bound).** For every $S \ge 2$, $d > 0$, and $\mu \ne 0$:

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

- S. Allesina and S. Tang, "Stability criteria for complex ecosystems", *Nature* 483 (2012), 205–208, Sec. "Mutualism and competition" and Supplementary Information §3. <https://doi.org/10.1038/nature10832>
