# Uniqueness of NMF under the sufficiently scattered condition

If both factors of a nonnegative matrix factorization are sufficiently scattered, the factorization is unique up to permutation and positive scaling; checking the condition is NP-complete.

**Theorem (Huang–Sidiropoulos–Swami).** Let $X=WH^\top$ with $W\in\mathbb R_{\ge0}^{m\times r}$ and $H\in\mathbb R_{\ge0}^{n\times r}$ of full column rank $r\ge2$. Say a nonnegative matrix $M$ with $r$ columns is sufficiently scattered if (i) its conic hull satisfies $\operatorname{cone}(M^\top)\supseteq\mathcal C$, where

$$
\mathcal C=\{x\in\mathbb R^r:\ \mathbf 1^\top x\ge\sqrt{r-1}\,\|x\|_2\}
$$

is a second-order cone, and (ii) $\operatorname{cone}(M^\top)^*\cap\operatorname{bd}\mathcal C^*=\{\lambda e_k:\lambda\ge0,\ k=1,\dots,r\}$, where $^*$ denotes the dual cone and $\operatorname{bd}$ the boundary. If both $W$ and $H$ are sufficiently scattered, then the nonnegative factorization is essentially unique: every pair of nonnegative $\tilde W,\tilde H$ with $X=\tilde W\tilde H^\top$ and inner dimension $r$ satisfies $\tilde W=W\Pi D$ and $\tilde H=H\Pi D^{-1}$ for a permutation matrix $\Pi$ and a positive diagonal matrix $D$. The analogous statement holds for symmetric factorizations $X=WW^\top$ with $W$ sufficiently scattered. Deciding whether a given matrix is sufficiently scattered is NP-complete.

## Expansion

Show that any alternative factorization corresponds to an invertible $Q$ with $WQ\ge0$ and $HQ^{-\top}\ge0$. Translate nonnegativity into cone inclusions $\operatorname{cone}(Q^\top)$ and its dual, and use condition (i) to place the rows of $Q$ in $\mathcal C^*$. Use the self-duality structure of second-order cones and condition (ii) to force each row of $Q$ to be a multiple of a unit vector, so $Q$ is a scaled permutation. For NP-completeness, reduce from a known NP-complete cone-containment problem.

## Depends on

- [Essential uniqueness of NMF when both factors are separable](../non-negative-matrix-factorization/eq-of-is-separable.md)

## Proof depends on

- [Essential uniqueness of NMF when both factors are separable](../non-negative-matrix-factorization/eq-of-is-separable.md)

## Sources

- K. Huang, N. D. Sidiropoulos and A. Swami, *Non-negative matrix factorization revisited: uniqueness and algorithm for symmetric decomposition*, IEEE Transactions on Signal Processing 62(1) (2014), uniqueness theorems for symmetric and asymmetric NMF. <https://doi.org/10.1109/TSP.2013.2285514>
