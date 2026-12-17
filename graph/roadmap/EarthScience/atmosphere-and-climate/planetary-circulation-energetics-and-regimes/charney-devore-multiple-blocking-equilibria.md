# Charney–DeVore multiple blocking equilibria

In a forced, damped barotropic channel flow over topography, the low-order Charney–DeVore truncation can have three steady states for the same forcing: a stable high-index zonal state, a stable low-index blocked state near topographic Rossby resonance, and an unstable state between them. Saddle-node bifurcations bound the region where they coexist.

Consider the quasi-geostrophic barotropic vorticity equation on a $\beta$-plane channel, periodic in $x$, with walls at $y=0,L$:

$$
\partial_t\nabla^2\psi+J\Big(\psi,\ \nabla^2\psi+\beta y+\frac{f_0}{H}h\Big)=-\kappa\big(\nabla^2\psi-\nabla^2\psi^*\big).
$$

Here $\kappa>0$ is the Ekman damping, $\psi^*$ is a zonal forcing profile, and $h=h_0\cos(kx)\sin(\pi y/L)$ is the topography. Truncate Galerkin-wise to one zonal mode, with zonal-wind amplitude $U$, and the two wave modes $\cos(kx)\sin(\pi y/L)$ and $\sin(kx)\sin(\pi y/L)$. Let $U^*>0$ be the forced zonal wind, $U_R=\beta/K^2>0$ the Rossby-resonant zonal wind (with $K^2=k^2+\pi^2/L^2$), and $U^*>U_R$.

1. (Steady states.) The steady wave amplitudes are the linear, damped topographic response to $U$. Substituting them into the zonal-momentum balance (forcing equals topographic form drag) shows that steady states correspond exactly to real roots of the cubic

    $$
    F(U)=(U^*-U)\big(\kappa^2+k^2(U-U_R)^2\big)-\gamma h_0^2U=0,
    $$

    where $\gamma>0$ depends only on the retained modes.

2. (Uniqueness and multiplicity.) For $h_0$ small enough at fixed $\kappa$, or $\kappa$ large enough at fixed $h_0$, $F$ has exactly one real root. For every sufficiently small $h_0>0$ there is $\kappa_0(h_0)>0$ such that, for $0<\kappa<\kappa_0(h_0)$, $F$ has three distinct real roots $U_1<U_2<U_3$. In this regime $U_3$ is close to $U^*$ (the high-index zonal state), and $U_1<U_R<U_2$ cluster around resonance, where the large-amplitude wave of $U_1$ is the low-index blocked state. When $\kappa\to0$, the two roots near resonance are

    $$
    U_{1,2}\approx U_R\mp h_0\sqrt{\frac{\gamma U_R}{k^2(U^*-U_R)}}.
    $$

3. (Stability and saddle-nodes.) Slave the wave to its steady response. The zonal flow then evolves by $\dot U=\kappa F(U)/(\kappa^2+k^2(U-U_R)^2)$. Since $F(U)\to-\infty$ as $U\to\infty$, $F'(U_1)<0$, $F'(U_2)>0$ and $F'(U_3)<0$, so $U_1$ and $U_3$ are stable and $U_2$ is unstable. The boundary of the three-equilibrium region in parameter space is the discriminant set $\{F=F'=0\}$. Crossing it, a stable state and the unstable state merge and disappear in a saddle-node bifurcation.

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Off the equator, geostrophic balance determines the velocity](../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)

## Sources

- J. G. Charney and J. G. DeVore, Multiple flow equilibria in the atmosphere and blocking, *Journal of the Atmospheric Sciences* 36 (1979), no. 7, pp. 1205-1216, [DOI:10.1175/1520-0469(1979)036<1205:mfeita>2.0.co;2](https://doi.org/10.1175/1520-0469(1979)036<1205:mfeita>2.0.co;2), at the abstract and the section on the highly truncated spectral barotropic channel model with topographic forcing, its equilibria and their stability, for items 1-3 (not read; unverified).
