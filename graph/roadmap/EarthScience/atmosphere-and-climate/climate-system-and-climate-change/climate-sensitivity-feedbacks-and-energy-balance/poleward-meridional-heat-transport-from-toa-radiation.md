# Poleward meridional energy transport from the top-of-atmosphere radiation budget

In a steady climate, the total northward energy transport across each latitude circle equals the integrated net top-of-atmosphere radiation over the polar cap to its south; it vanishes at both poles, and its interior extrema occur only at latitudes where the zonal-mean net radiation is zero.

Let $R_E > 0$ be the Earth's radius and let $R_{\mathrm{TOA}} : [-\pi/2, \pi/2] \to \mathbb{R}$ be the zonal-mean, time-mean net downward radiative flux at the top of the atmosphere ($\mathrm{W\,m^{-2}}$), assumed continuous in latitude $\varphi$. The area of the band between $\varphi$ and $\varphi + d\varphi$ is $2\pi R_E^2\cos\varphi\,d\varphi$ (the continuum limit of [latitude-band cell areas](../../../geophysical-data-and-inversion/area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md)). Assume a steady state: the time-mean energy storage tendency of atmosphere, ocean, land and ice vanishes in every polar cap, and energy crosses the boundary of a cap only as radiation at the top of the atmosphere and as horizontal transport across its edge. Define the total northward energy transport (in $\mathrm{W}$) across latitude $\varphi$ by

$$
H(\varphi) = 2\pi R_E^2 \int_{-\pi/2}^{\varphi} R_{\mathrm{TOA}}(\varphi')\cos\varphi'\,d\varphi' .
$$

**Theorem.** Then, by energy conservation in the cap south of $\varphi$, $H(\varphi)$ is the transport across that latitude circle, and:

1. $H(-\pi/2) = 0$ and, by global balance $\int_{-\pi/2}^{\pi/2} R_{\mathrm{TOA}}\cos\varphi\,d\varphi = 0$, also $H(\pi/2) = 0$.
2. $H \in C^1$ with $H'(\varphi) = 2\pi R_E^2\,R_{\mathrm{TOA}}(\varphi)\cos\varphi$, so every interior local extremum of $H$ lies at a zero of $R_{\mathrm{TOA}}$.
3. If $R_{\mathrm{TOA}}$ is even in $\varphi$ and there is $\varphi_0 \in (0, \pi/2)$ with $R_{\mathrm{TOA}} > 0$ on $(-\varphi_0, \varphi_0)$ and $R_{\mathrm{TOA}} < 0$ for $\varphi_0 < |\varphi| < \pi/2$, then $H$ is odd, $H(0) = 0$, $H > 0$ on $(0, \pi/2)$ and $H < 0$ on $(-\pi/2, 0)$: transport is poleward in both hemispheres, with maximum poleward transport exactly at $\pm\varphi_0$.

Proof sketch: (1) and (2) are the fundamental theorem of calculus. For (3), the integrand is even, so $H$ is odd and $H(0)$ equals half the global integral, which is zero. On the open interval $(0, \varphi_0)$, $H' > 0$, so the continuous $H$ is strictly increasing on $[0, \varphi_0]$, and $H(0) = 0$ gives $H > 0$ on $(0, \varphi_0]$; on $(\varphi_0, \pi/2)$, $H' < 0$, so $H$ is strictly decreasing on $[\varphi_0, \pi/2]$, and $H(\pi/2) = 0$ gives $H > 0$ on $[\varphi_0, \pi/2)$. At the join $R_{\mathrm{TOA}}(\varphi_0) = 0$ by continuity, so $H'(\varphi_0) = 0$ and $\varphi_0$ is the maximum; oddness covers the southern hemisphere. The area weight is that of the cap south of $\varphi$, $\int_{-\pi/2}^{\varphi}2\pi R_E^2\cos\varphi'\,d\varphi' = 2\pi R_E^2(1 + \sin\varphi)$, which equals $4\pi R_E^2$ at $\varphi = \pi/2$ as for the latitude-band cells.

Scope: $H$ is fixed by radiation alone and says nothing about how it is carried; its split between atmosphere and ocean is the subject of [Bjerknes compensation](atmospheric-vs-oceanic-energy-transport-and-bjerknes-compensation.md). The [one-dimensional Budyko–Sellers model](../../budyko-sellers-energy-balance/one-dimensional-diffusive-budyko-sellers-ebm.md) is one application: it closes the same transport as meridional diffusion of surface temperature, and its steady states satisfy this identity; the identity itself uses no such closure.

## Depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](../../budyko-sellers-energy-balance/one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Cell areas of a latitude partition are nonnegative and sum to 4πR²](../../../geophysical-data-and-inversion/area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md)

## Proof depends on

- [Cell areas of a latitude partition are nonnegative and sum to 4πR²](../../../geophysical-data-and-inversion/area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md)

## Sources

- D. L. Hartmann, Global Physical Climatology, 2nd ed., Elsevier (2016), Section 2.9, [DOI:10.1016/C2009-0-00030-0](https://doi.org/10.1016/C2009-0-00030-0)
- C. Wunsch, The Total Meridional Heat Flux and Its Oceanic and Atmospheric Partition, J. Climate 18 (2005), 4374–4380, [DOI:10.1175/JCLI3539.1](https://doi.org/10.1175/JCLI3539.1)
