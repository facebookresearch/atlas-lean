# Kontsevich's piecewise-linear representatives of the first Chern classes

Let $2g - 2 + n > 0$, and let $e(\Gamma)$ be a cell of the combinatorial moduli space of metric ribbon graphs of genus $g$ with $n$ numbered boundary cycles. Number the edges of the $i$-th boundary cycle of $\Gamma$ in their cyclic order as $s_0, \dots, s_{k-1}$, write $l_j \colon e(\Gamma) \to \mathbb{R}_{>0}$ for the length of $s_j$, and let $p_i = \sum_j l_j$ be the length of the $i$-th boundary cycle. Put

$$\omega_i(\Gamma) := \sum_{0 \le j < j' \le k-1} d(l_j/p_i) \wedge d(l_{j'}/p_i).$$

Then $\omega_i(\Gamma)$ depends only on $\Gamma$, and on each cell $e(\Gamma')$ in the closure of $e(\Gamma)$ it induces $\omega_i(\Gamma')$. So the forms $\omega_i(\Gamma)$ glue to a piecewise smooth $2$-form $\omega_i$, which represents the first Chern class of the $U(1)$-bundle associated with the line bundle $\mathcal{L}_i$; the fibre of that bundle over a metric ribbon graph is its $i$-th boundary cycle.

## Depends on

- [Metric ribbon graphs and the Strebel–Harer–Penner–Kontsevich orbicell decomposition](../metric-ribbon-graphs-and-orbicell-decomposition.md), for the cells $e(\Gamma)$, their edge lengths and the boundary cycles
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/psi-classes-on-mbar-gn.md), for the line bundles $\mathcal{L}_i$

## Sources

- E. Looijenga, *Intersection theory on Deligne–Mumford compactifications (after Witten and Kontsevich)*, Séminaire Bourbaki, Exp. 768, Astérisque 216 (1993), §2, p. 193 (the cells and the boundary-cycle lengths) and p. 194 (the forms $\omega_i$), [https://www.numdam.org/item/SB_1992-1993__35__187_0/](https://www.numdam.org/item/SB_1992-1993__35__187_0/).
