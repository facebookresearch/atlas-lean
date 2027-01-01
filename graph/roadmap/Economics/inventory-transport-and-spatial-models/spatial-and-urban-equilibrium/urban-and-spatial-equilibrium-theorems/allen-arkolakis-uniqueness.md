# Allen–Arkolakis existence and uniqueness of spatial equilibrium

In the gravity model of the spatial economy with productivity and amenity spillovers of elasticities $\alpha$ and $\beta$, and symmetric trade costs, a regular spatial equilibrium exists and is unique, up to the scale of wages, under the conditions $\gamma_1\ne0$ and $|\gamma_2/\gamma_1|\le1$ on the two combinations of elasticities defined below. For $\alpha+\beta\le0$ they hold whenever $\beta-\alpha\le2$, except at $\alpha=-1$, $\beta=1$.

**Setting.** Take the quantitative spatial equilibrium with $N\ge 2$ locations, $\sigma>1$, finite trade costs $\tau_{ij}\ge 1$, fundamentals $\bar A_i>0$, $\bar u_i>0$, population $\bar L>0$, and spillovers $A_i=\bar A_iL_i^{\alpha}$, $u_i=\bar u_iL_i^{\beta}$. A regular equilibrium has $L_i>0$ and $w_i>0$ for every $i$; wages are normalised by $\sum_iw_iL_i=\bar L$.

**Theorem (Allen and Arkolakis 2014, Theorem 2 and Appendix A.1.3).** Assume symmetric trade costs $\tau_{ij}=\tau_{ji}$. Let $\gamma_1=1-\alpha(\sigma-1)-\beta\sigma$ and $\gamma_2=1+\alpha\sigma+\beta(\sigma-1)$. If $\gamma_1\ne0$, a regular spatial equilibrium exists. If also $|\gamma_2/\gamma_1|\le1$, the regular spatial equilibrium $(L,w,W)$ is unique with the stated wage normalization.

**Remark.** Since $\gamma_1-\gamma_2=-(2\sigma-1)(\alpha+\beta)$ and $\gamma_1+\gamma_2=2+\alpha-\beta$, the conditions $\alpha+\beta\le0$ and $\beta-\alpha\le2$ give $\gamma_1\ge|\gamma_2|$, with $\gamma_1=0$ only at $\alpha=-1$, $\beta=1$. When $\alpha+\beta>0$, multiple regular equilibria can occur, so the sign condition cannot be dropped in general. It is not sufficient alone either: with two identical locations, free trade, $\alpha=-1$ and $\beta=1$, both $\gamma_1$ and $\gamma_2$ vanish, and every positive split of the population is an equilibrium with equal wage bills.

## Expansion

- Combine goods-market clearing and welfare equalisation. Put $T_{ij}=\tau_{ij}^{1-\sigma}$, $a_i=(w_i/A_i)^{1-\sigma}$ and $S_i=\sum_jT_{ij}a_j$. By symmetry and market clearing $w_iL_i\propto a_iS_i$, and equal welfare gives $S_i\propto(u_iw_i)^{1-\sigma}$. Eliminating wages leaves $L_i^{\tilde\sigma\gamma_1}\propto\sum_jK_{ij}L_j^{\tilde\sigma\gamma_2}$ with $\tilde\sigma=\frac{\sigma-1}{2\sigma-1}$ and a positive kernel $K_{ij}$ built from $\tau_{ij}^{1-\sigma}$ and fundamentals.
- Apply a nonlinear Perron–Frobenius or Brouwer fixed-point argument on the normalised simplex to the vector of the $L_i^{\tilde\sigma\gamma_1}$ to obtain existence of a strictly positive solution; since $K$ is positive, the map sends the interior of the simplex into a compact subset of it.
- Under $\gamma_1\ne0$ and $|\gamma_2/\gamma_1|\le1$ the induced map does not expand the Hilbert projective metric, and since the kernel is positive this yields uniqueness up to scale.

## Depends on

- [Quantitative spatial equilibrium](quantitative-spatial-equilibrium.md)

## Proof depends on

- [Quantitative spatial equilibrium](quantitative-spatial-equilibrium.md)

## Sources

- Allen, T. and Arkolakis, C. (2014). Trade and the topography of the spatial economy. Quarterly Journal of Economics 129(3), 1085–1140. [doi:10.1093/qje/qju016](https://doi.org/10.1093/qje/qju016)
