# Allen–Arkolakis existence and uniqueness of spatial equilibrium

In the gravity model of the spatial economy with productivity and amenity spillovers of elasticities $\alpha$ and $\beta$, a regular spatial equilibrium exists and is unique, up to the scale of wages, whenever $\alpha+\beta\le 0$.

**Setting.** Take the quantitative spatial equilibrium with $N\ge 2$ locations, $\sigma>1$, finite trade costs $\tau_{ij}\ge 1$, fundamentals $\bar A_i>0$, $\bar u_i>0$, population $\bar L>0$, and spillovers $A_i=\bar A_iL_i^{\alpha}$, $u_i=\bar u_iL_i^{\beta}$. A regular equilibrium has $L_i>0$ and $w_i>0$ for every $i$; wages are normalised by $\sum_iw_iL_i=\bar L$.

**Theorem (Allen and Arkolakis 2014, Theorem 2 and Appendix A.1.3).** Assume symmetric trade costs $\tau_{ij}=\tau_{ji}$. Let $\gamma_1=1-\alpha(\sigma-1)-\beta\sigma$ and $\gamma_2=1+\alpha\sigma+\beta(\sigma-1)$. If $\gamma_1\ne0$, a regular spatial equilibrium exists. If also $|\gamma_2/\gamma_1|\le1$, the regular spatial equilibrium $(L,w,W)$ is unique with the stated wage normalization.

**Remark.** When $\alpha+\beta>0$, multiple regular equilibria can occur, so the sign condition cannot be dropped in general.

## Expansion

- Combine goods-market clearing and welfare equalisation into a system of the form $L_i^{\tilde\sigma\gamma_1}w_i^{\tilde\sigma\gamma_2}\propto\sum_jK_{ij}L_j^{\cdot}w_j^{\cdot}$ with positive kernel $K_{ij}$ built from $\tau_{ij}^{1-\sigma}$ and fundamentals.
- Apply a nonlinear Perron–Frobenius or Brouwer fixed-point argument on the normalised simplex to obtain existence of a strictly positive solution.
- Under $\alpha+\beta\le 0$ the induced map is a contraction in the Hilbert projective metric, which yields uniqueness up to scale.

## Depends on

- [Quantitative spatial equilibrium](quantitative-spatial-equilibrium.md)

## Proof depends on

- [Quantitative spatial equilibrium](quantitative-spatial-equilibrium.md)

## Sources

- Allen, T. and Arkolakis, C. (2014). Trade and the topography of the spatial economy. Quarterly Journal of Economics 129(3), 1085–1140. [doi:10.1093/qje/qju016](https://doi.org/10.1093/qje/qju016)
