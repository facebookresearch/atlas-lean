# Plane-parallel airmass factor and Chapman grazing-incidence function

The airmass factor is defined as slant over vertical optical depth along a solar beam through a column with positive vertical depth: $\sec\theta_0$ in a plane-parallel atmosphere, and Chapman's grazing-incidence function $\mathrm{Ch}(X, \theta_0)$, with $X = R/H$, in a spherical exponential atmosphere.

**Plane-parallel airmass.** Let the absorption coefficient $k(z) \ge 0$ be integrable on $[z, \infty)$ with vertical [optical depth](../../optical-depth-and-transmission/optical-depth.md) $\tau_v(z) = \int_z^\infty k > 0$, and let a ray reach height $z$ at zenith angle $\theta_0 \in [0, \pi/2)$ ([solar zenith angle](solar-zenith-angle-and-day-length.md)), with $\mu = \cos\theta_0 > 0$. In a plane-parallel atmosphere path length is $ds = dz/\mu$, so the slant optical depth and airmass factor are defined by

$$
\tau_{\mathrm{slant}}(z) = \frac{\tau_v(z)}{\mu}, \qquad m = \frac{\tau_{\mathrm{slant}}}{\tau_v} = \sec\theta_0,
$$

with $e^{-\tau_v/\mu}$ the direct-beam transmittance. Geometrically $m = \sec\theta_0$ for any column; the ratio form needs $\tau_v > 0$.

**Chapman function.** Let the absorber decay exponentially above a reference sphere of radius $R > 0$, $k = k_0 e^{-(\varrho - R)/H}$ at distance $\varrho \ge R$ from the planet's centre with $k_0 > 0$, as in an [isothermal atmosphere](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md) of scale height $H > 0$, so $\tau_v(R) = k_0 H > 0$. Along a straight ray leaving radius $R$ at zenith angle $\theta_0 \in [0, \pi/2]$, a point at path length $Ru$ ($u \ge 0$) has $\varrho = R\sqrt{1 + u^2 + 2u\cos\theta_0}$. The Chapman function is defined as $\tau_{\mathrm{slant}}/\tau_v$, which evaluates to

$$
\mathrm{Ch}(X, \theta_0) = X\int_0^\infty \exp\!\Bigl(-X\bigl(\sqrt{1 + u^2 + 2u\cos\theta_0} - 1\bigr)\Bigr)\,du, \qquad X = \frac{R}{H} > 0,
$$

finite for every $X > 0$ and $\theta_0 \in [0, \pi/2]$, since the exponent is at most $-Xu/2$ for $u \ge 2$, and equal to $1$ at $\theta_0 = 0$. For each fixed $\theta_0 \in [0, \pi/2)$, Laplace's method at $u = 0$ gives $\mathrm{Ch}(X, \theta_0) \to \sec\theta_0$ as $X \to \infty$, recovering the flat-atmosphere airmass. At the horizon the airmass is finite at each fixed curvature but grows without bound in the flat limit: $\mathrm{Ch}(X, \pi/2) \sim \sqrt{\pi X/2}$ as $X \to \infty$. For Earth, $X$ is about $900$ for $H \approx 7\ \mathrm{km}$.

## Depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)
- [Hydrostatic isothermal atmosphere and its scale height](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)
- [Solar zenith angle and astronomical day length](solar-zenith-angle-and-day-length.md)

## Proof depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)
- [Hydrostatic isothermal atmosphere and its scale height](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)

## Sources

- S. Chapman, The absorption and dissociative or ionizing effect of monochromatic radiation in an atmosphere on a rotating earth, Part II, Proc. Phys. Soc. 43 (1931), 483–501, [DOI:10.1088/0959-5309/43/5/302](https://doi.org/10.1088/0959-5309/43/5/302)
- G. Brasseur and S. Solomon, Aeronomy of the Middle Atmosphere, 3rd ed., Springer (2005), Section 4.2, [DOI:10.1007/1-4020-3824-0](https://doi.org/10.1007/1-4020-3824-0)
