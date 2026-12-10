# Extrema of the two-egg-pool reproduction number

This page studies a linear partially migrating population with two egg pools, one for future migrants and one for future residents. It asks how the coupled basic reproduction number depends on the two egg-allocation fractions, and where on the square of allocation pairs it is largest.

**Linear models.** Let $A^s_n$ and $A^r_m$ be the Leslie-type projection matrices of an isolated $n$-stage migrant population and an isolated $m$-stage resident population (fecundities $f_i$ in the first row, survival probabilities $t_i$ on the subdiagonal), with basic reproduction numbers $R^s_0$ and $R^r_0$, where $R_0 = \rho(F(I - T)^{-1})$ for the fecundity part $F$ and transition part $T$. Here $\rho$ is the spectral radius, and $F$ and $T$ are obtained from the projection matrix by setting all $t_i = 0$, respectively all $f_i = 0$.

With **two egg pools**, migrants put a fraction $\phi_s$ of their eggs into the migrant pool and residents a fraction $\phi_r$ into the resident pool. The remaining fractions $1 - \phi_s$ and $1 - \phi_r$ go into the other pool. On $D = [0,1]^2$, the set of pairs $(\phi_s, \phi_r)$, the coupled reproduction number is

$$R^{c2}_0(\phi_s,\phi_r) = \rho\begin{pmatrix}\phi_s R^s_0 & (1 - \phi_r)R^r_0\\ (1 - \phi_s)R^s_0 & \phi_r R^r_0\end{pmatrix} = \frac{\phi_s R^s_0 + \phi_r R^r_0 + \sqrt{(\phi_s R^s_0 + \phi_r R^r_0)^2 - 4R^s_0 R^r_0(\phi_s + \phi_r - 1)}}{2}.$$

**Proposition.** If $R^s_0 = R^r_0$, then $R^{c2}_0 \equiv R^s_0$ on $D = [0,1]^2$. If $R^s_0 \ne R^r_0$, $R^{c2}_0$ has no interior extrema on $D$; for $R^r_0 < R^s_0$ its maximum $R^s_0$ is attained on the edge $\phi_s = 1$, and for $R^s_0 < R^r_0$ its maximum $R^r_0$ on the edge $\phi_r = 1$. Thus mixing life histories never raises the reproduction number above that of the better pure strategy.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

The two-pool matrix $\begin{pmatrix}\phi_s R^s_0 & (1-\phi_r)R^r_0\\ (1-\phi_s)R^s_0 & \phi_r R^r_0\end{pmatrix}$ is the next-generation matrix between egg pools; its spectral radius is the larger root of its characteristic polynomial. Computing the gradient shows it vanishes only where $R^s_0 = R^r_0$, so extrema lie on the boundary, where direct evaluation gives the stated maxima.

## Sources

- Anushaya Mohapatra, Haley A. Ohms, David A. Lytle, Patrick De Leenheer, "Population models with partial migration", Journal of Difference Equations and Applications 22 (2016), 316–329, <https://doi.org/10.1080/10236198.2015.1091451>. Published version of arXiv:1510.00840, cited next; locators there refer to the arXiv version.
- Anushaya Mohapatra, Haley A. Ohms, David A. Lytle, Patrick De Leenheer, "Population models with partial migration", arXiv (2015). Proposition 2.1 (Section 2.2). <https://doi.org/10.48550/arXiv.1510.00840>
