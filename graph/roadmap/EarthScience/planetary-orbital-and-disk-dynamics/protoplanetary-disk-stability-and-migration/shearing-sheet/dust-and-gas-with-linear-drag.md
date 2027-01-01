# Dust and gas with linear drag in the Keplerian sheet

Use the local frame of the [planar shearing sheet](planar-shearing-sheet.md) with rotation rate $\Omega>0$ and Keplerian shear, $q=3/2$: $x$ increases radially outward and $y$ in the direction of orbital motion. The gas and the dust are two fluids in the plane with constant densities $\rho_g,\rho_d>0$; put $\epsilon=\rho_d/\rho_g$. There is no vertical motion, self-gravity or viscosity. The constant $t_s>0$ is the stopping time of the dust. Instead of a pressure field, the pressure gives the gas the constant radial acceleration $2\eta\Omega V_K$, positive outward, where $V_K>0$ is the circular speed and $\eta$ is real. So this acceleration points outward for $\eta>0$ and inward for $\eta<0$.

The total velocities $(U_d,V_d)$ of the dust and $(U_g,V_g)$ of the gas in this frame are real $C^1$ fields on the plane over an open time interval. A solution obeys $\partial_xU_i+\partial_yV_i=0$ for $i=d,g$ and

$$
\begin{aligned}
D_dU_d-2\Omega V_d&=3\Omega^2x-(U_d-U_g)/t_s,&
D_dV_d+2\Omega U_d&=-(V_d-V_g)/t_s,\\
D_gU_g-2\Omega V_g&=3\Omega^2x+2\eta\Omega V_K+\epsilon(U_d-U_g)/t_s,&
D_gV_g+2\Omega U_g&=\epsilon(V_d-V_g)/t_s,
\end{aligned}
$$

where $D_i=\partial_t+U_i\partial_x+V_i\partial_y$. The drag forces on the two fluids per unit volume are opposite to each other. The background shear $-\tfrac32\Omega x$ is included in $V_d$ and $V_g$, not added to them.

## Depends on

- [Planar incompressible shearing sheet](planar-shearing-sheet.md), for the frame, the tidal term $2\Omega Sx=3\Omega^2x$ and the material derivative
- [Coordinate partial derivative](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

None.

## Expansion

Compare the equations with the two-fluid equations in the article cited below, which are written for a disk with vertical structure.

## Sources

- [A. N. Youdin and J. Goodman, *Streaming instabilities in protoplanetary disks*, The Astrophysical Journal 620 (2005), 459–469; numbering of arXiv:astro-ph/0409263v1, §2, (3)–(4), (7), p. 5, for the drag and pressure terms; $\rho_d=\rho_p$][youdinGoodman2004streamingv1].
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II.C, (17), (22), p. 4, for the Keplerian tidal and Coriolis terms][armitage2022diskv1].

The planar form with constant densities is this page's own.

[youdinGoodman2004streamingv1]: https://arxiv.org/abs/astro-ph/0409263v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
