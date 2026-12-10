# Angular-momentum-conserving potential-temperature profile of a Hadley cell

In the small-angle Boussinesq limit of an inviscid axisymmetric Hadley circulation with zero surface zonal wind, combining equatorial angular-momentum conservation with thermal-wind balance forces the vertically averaged potential temperature to decrease as the fourth power of latitude.

Let $\Omega, a, g, H, \theta_0 > 0$ denote planetary rotation rate, planetary radius, gravitational acceleration, tropopause height, and reference potential temperature. Consider an axisymmetric Boussinesq Hadley cell spanning $z \in [0, H]$ in which upper-branch air at $z = H$ conserves equatorial [axial angular momentum](../../geophysical-fluid-dynamics/angular-momentum-in-the-general-circulation/angular-momentum-zonal-wind.md), giving $u_M(\varphi) = \Omega a \sin^2\varphi/\cos\varphi$, while surface drag keeps $u(\varphi, 0) = 0$.

In the Held–Hou small-angle limit ($|\varphi| \ll 1$, where $\sin\varphi \approx \varphi$, $\cos\varphi \approx 1$, $f \approx 2\Omega\varphi$, and $u_M(\varphi) \approx \Omega a \varphi^2$), vertically integrating the Boussinesq [thermal-wind relation](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md) $f\,\partial_z u = -(g/(a\theta_0))\,\partial_\varphi \theta$ from $z = 0$ to $z = H$ for the vertically averaged potential temperature $\theta_M(\varphi) = \frac{1}{H}\int_0^H \theta(\varphi, z)\,dz$ gives

$$
\frac{d\theta_M}{d\varphi} = -\frac{2\Omega^2 a^2 \theta_0}{g H}\,\varphi^3.
$$

Integrating from the equator $\varphi = 0$ yields the unique quartic angular-momentum-conserving potential-temperature profile:

$$
\theta_M(\varphi) = \theta_M(0) - \theta_0\,\frac{\Omega^2 a^2}{2 g H}\,\varphi^4.
$$

Because $\theta_M(\varphi)$ is flatter than a quadratic profile near the equator, an angular-momentum-conserving Hadley cell weakens the tropical meridional temperature gradient relative to radiative equilibrium.

## Depends on

- [Zonal wind of a parcel conserving angular momentum from the equator](../../geophysical-fluid-dynamics/angular-momentum-in-the-general-circulation/angular-momentum-zonal-wind.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

- [Zonal wind of a parcel conserving angular momentum from the equator](../../geophysical-fluid-dynamics/angular-momentum-in-the-general-circulation/angular-momentum-zonal-wind.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Sources

- I. M. Held and A. Y. Hou, *Nonlinear axially symmetric circulations in a nearly inviscid atmosphere*, J. Atmos. Sci. 37(3) (1980), 515–533, Section 3, [DOI:10.1175/1520-0469(1980)037<0515:NASCIA>2.0.CO;2](https://doi.org/10.1175/1520-0469(1980)037<0515:NASCIA>2.0.CO;2).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 14.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
