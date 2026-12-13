# Maxwell–Mason diffusional droplet growth and size-spectrum narrowing

**Theorem.** Quasi-steady vapor diffusion to a droplet and conduction of the released latent heat give $r\,dr/dt = (S - 1 - a/r + b/r^3)/(F_k + F_d)$; if curvature and solute terms are negligible and two droplets share a positive supersaturation history, the gap between their radii strictly decreases.

Let a droplet of radius $r > 0$ sit in air at temperature $T > 0$ with ambient vapor pressure $e = S\,e_s(T)$, $S > 0$. Let $D > 0$ be the vapor diffusivity, $K > 0$ the thermal conductivity of air, $L_v > 0$ the latent heat with $L_v > R_v T$, $R_v > 0$ the vapor gas constant and $\rho_w > 0$ the liquid density, and let $a, b > 0$ be the [Köhler](kohler-curve-and-critical-supersaturation.md) curvature and solute coefficients. Assume quasi-steady spherically symmetric diffusion and conduction fields in the continuum regime (radius much larger than the mean free path of air), a surface temperature $T_r$ close enough to $T$ to linearize the [Clausius–Clapeyron relation](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md), and conduction of all released latent heat to the air.

**Growth equation.** The mass flux $dm/dt = 4\pi r D(\rho_{v\infty} - \rho_{vr})$ with $\rho_{vr} = e_{\mathrm{eq}}(T_r)/(R_v T_r)$, the heat balance $L_v\,dm/dt = 4\pi r K(T_r - T)$, and the surface equilibrium $e_{\mathrm{eq}}(T_r) = e_s(T_r)(1 + a/r - b/r^3)$ give, to first order in $S - 1$, $a/r$, $b/r^3$ and $T_r - T$,

$$
r\frac{dr}{dt} = \frac{S - 1 - a/r + b/r^3}{F_k + F_d}, \qquad F_k = \left(\frac{L_v}{R_v T} - 1\right)\frac{L_v\rho_w}{K T}, \qquad F_d = \frac{\rho_w R_v T}{D\,e_s(T)} .
$$

Both $F_k$ and $F_d$ are positive (the $-1$ in $F_k$ comes from linearizing the factor $1/T_r$ in $\rho_{vr}$), with units of seconds per square metre.

**Spectrum narrowing.** Neglect $a/r$ and $b/r^3$, let $G = 1/(F_k + F_d) > 0$ be constant, and let two droplets with $0 < r_1(0) < r_2(0)$ share a continuous supersaturation history $s(t) = S(t) - 1 > 0$. From $r_i\,dr_i/dt = G s(t)$, $r_i(t)^2 = r_i(0)^2 + I(t)$ with $I(t) = 2G\int_0^t s$, so $I(0) = 0$ and $I$ is strictly increasing; for constant $s$ this is the [parabolic growth law](../../diffusion-limited-droplet-growth/radius-sq.md). Hence

$$
r_2(t) - r_1(t) = \frac{r_2(0)^2 - r_1(0)^2}{r_1(t) + r_2(t)},
$$

with constant positive numerator and strictly increasing denominator, so the gap strictly decreases, and tends to $0$ if $I(t) \to \infty$. Within this common-history model, condensation narrows the spectrum; supersaturation fluctuations between droplets, outside the model, can broaden it.

## Depends on

- [Squared droplet radius follows the parabolic growth law](../../diffusion-limited-droplet-growth/radius-sq.md)
- [Köhler curve and critical supersaturation for cloud-droplet activation](kohler-curve-and-critical-supersaturation.md)

## Proof depends on

- [Squared droplet radius follows the parabolic growth law](../../diffusion-limited-droplet-growth/radius-sq.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Sources

- B. J. Mason, The Physics of Clouds, 2nd ed., Clarendon Press (1971), Chapter 3
- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 7
- H. R. Pruppacher and J. D. Klett, Microphysics of Clouds and Precipitation, 2nd ed., Springer (2010), Sections 13.1–13.2.2, [DOI:10.1007/978-0-306-48100-0](https://doi.org/10.1007/978-0-306-48100-0)
