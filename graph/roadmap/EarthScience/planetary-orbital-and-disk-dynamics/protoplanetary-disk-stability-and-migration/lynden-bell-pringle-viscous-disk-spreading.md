# Lynden-Bell–Pringle self-similar viscous disk spreading theorem

A thin Keplerian disk with power-law viscosity evolves through an exact self-similar solution in which mass accretes inward while angular momentum is carried outward.

Let a thin axisymmetric disk orbit a point mass $M$ with Keplerian angular velocity $\Omega=\sqrt{GM/R^3}$, surface density $\Sigma(R,t)$ and kinematic viscosity $\nu(R)$. Conservation of mass and angular momentum gives

$$
\frac{\partial\Sigma}{\partial t}=\frac{3}{R}\frac{\partial}{\partial R}\left[R^{1/2}\frac{\partial}{\partial R}\left(\nu\Sigma R^{1/2}\right)\right],\qquad v_R=-\frac{3}{\Sigma R^{1/2}}\frac{\partial}{\partial R}\left(\nu\Sigma R^{1/2}\right).
$$

Suppose $\nu=\nu_1(R/R_1)^\gamma$ with constants $R_1,\nu_1>0$ and $\gamma<2$. Let $r=R/R_1$, $t_\nu=R_1^2/(3(2-\gamma)^2\nu_1)$ and $T=1+t/t_\nu$. Then for every constant $C>0$,

$$
\Sigma(R,t)=\frac{C}{3\pi\nu_1r^\gamma}T^{-(5/2-\gamma)/(2-\gamma)}\exp\left(-\frac{r^{2-\gamma}}{T}\right)
$$

is an exact solution for $t\ge0$, and along it:

1. The disk mass decays as $M_d(t)=M_d(0)\,T^{-1/(2(2-\gamma))}$.

2. The total angular momentum $\int_0^\infty2\pi R^3\Omega\Sigma\,dR$ is independent of $t$.

3. Gas flows inward ($v_R<0$) for $R<R_t(t)$ and outward for $R>R_t(t)$, where

    $$
    R_t(t)=R_1\left(\frac{T}{2(2-\gamma)}\right)^{1/(2-\gamma)}
    $$

    increases without bound. Thus as $t\to\infty$ almost all the mass is accreted by the central body while the angular momentum is carried to arbitrarily large radii by a vanishing fraction of the mass.

## Depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

None.

## Sources

- D. Lynden-Bell and J. E. Pringle, The evolution of viscous discs and the origin of the nebular variables, *Monthly Notices of the Royal Astronomical Society* 168 (1974), no. 3, pp. 603-637, [DOI:10.1093/mnras/168.3.603](https://doi.org/10.1093/mnras/168.3.603), credited for the self-similar solution with power-law viscosity, as presented in P. J. Armitage, *Astrophysics of Planet Formation*, 2nd edition, Cambridge University Press (2020), Section 3.2.2 (Solutions to the Disk Evolution Equation), pp. 91-95, [DOI:10.1017/9781108344227](https://doi.org/10.1017/9781108344227) (not read; unverified).
