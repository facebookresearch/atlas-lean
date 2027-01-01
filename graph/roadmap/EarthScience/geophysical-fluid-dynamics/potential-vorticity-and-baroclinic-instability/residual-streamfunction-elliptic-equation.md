# Elliptic equation for the residual streamfunction

In balanced motion, vertical changes in zonal forcing and meridional changes in heating both drive the residual circulation.

Use the [forced TEM balances](forced-tem-balances.md) for quasi-geostrophic Boussinesq motion in $\beta$-plane geometry. Take $y$ as northward distance and $z$ as height. Fix a nonzero Coriolis reference value $f_0$, constant reference density $\rho_0>0$ and a smooth profile $N(z)>0$ of buoyancy frequency. All fields are smooth on an open meridional section and an open interval of time. Let

$$
G=\rho_0^{-1}(\partial_y F_y+\partial_z F_z)+\bar X
$$

be the total zonal acceleration supplied by eddies and external forcing, and let $\bar Q$ be the mean heating expressed as a buoyancy tendency. Suppose the zonal mean wind $\bar u$ and buoyancy anomaly $\bar b$ satisfy [thermal wind balance](../thermal-wind-balance/thermal-wind-of-hydrostatic.md), $f_0\partial_z\bar u=-\partial_y\bar b$, throughout that interval.

For any streamfunction $\chi$ representing the residual velocities by $V^*=\partial_z\chi$ and $W^*=-\partial_y\chi$, the interior diagnostic equation is

$$
f_0^2\partial_z^2\chi+N^2\partial_y^2\chi
=-f_0\partial_z G-\partial_y\bar Q.
$$

## Depends on

- [Transformed Eulerian mean: forced momentum and buoyancy budgets](forced-tem-balances.md)
- [Thermal wind from hydrostatic and geostrophic balance](../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

None.

## Sources

- P. H. Haynes, [*Fluid Dynamics of Climate (PHH part)*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf), Cambridge Part III, 27 November 2020, §9.2, p. 7, and §14.1, p. 29, (14.2), for the streamfunction sign, thermal wind and the Cartesian equation with eddies alone. His flux is per unit mass.
- M.-A. Knietzsch, A. Schröder, V. Lucarini and F. Lunkeit, [*The impact of oceanic heat transport on the atmospheric circulation*](https://esd.copernicus.org/articles/6/591/2015/esd-6-591-2015.pdf), Earth Syst. Dynam. 6 (2015), Appendix A, p. 610, right column, equation for $\psi_{\rm res}$, for the joint heating, friction and eddy terms. Here $z$ replaces pressure as the vertical coordinate, the metric and reference coefficients are fixed locally, and $\bar Q$ denotes heating in buoyancy units.
