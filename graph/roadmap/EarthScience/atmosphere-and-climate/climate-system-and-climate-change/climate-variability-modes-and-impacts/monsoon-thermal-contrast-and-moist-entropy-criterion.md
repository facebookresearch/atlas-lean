# Plumb–Hou–Emanuel moist-entropy threshold for thermally direct monsoons

In axisymmetric convective quasi-equilibrium, a balanced radiative–convective state with no overturning must keep tropopause absolute vorticity of the sign of the Coriolis parameter; at an off-equatorial maximum of subcloud moist entropy this fails, excluding the state at rest, once the entropy curvature exceeds a rotation threshold.

Let $\Omega > 0$ be the planetary rotation rate, $a > 0$ the planetary radius, and $\varphi \in (0, \pi/2)$ latitude in the northern hemisphere. Consider a steady, zonally symmetric atmosphere with zonal wind $u(\varphi, p)$ and absolute angular momentum per unit mass $M = \Omega a^2\cos^2\varphi + u\,a\cos\varphi$. Assume, for each $\varphi$ in the interval considered:

- gradient-wind balance in the free troposphere, between fixed pressures $p_b$ (top of the subcloud layer) and $p_t \in (0, p_b)$ (tropopause), with Coriolis parameter $f = 2\Omega\sin\varphi$;
- fixed total water composition: saturated air with a given total-water content, whose specific enthalpy is a $C^2$ function $h(s, p)$ of specific entropy and pressure with $dh = T\,ds + \alpha\,dp$ ($\alpha$ the specific volume), as for reversible saturated ascent at fixed total water;
- convective quasi-equilibrium: the free-tropospheric temperature lies on the moist adiabat whose saturation moist entropy equals the subcloud moist entropy $s_b(\varphi)$ (equivalently $s_b = c_p\ln\theta_e$ plus a constant, with $\theta_e$ the [equivalent potential temperature](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)), with $s_b \in C^2$, $T_b - T_t$ continuously differentiable in $\varphi$, and temperature decreasing monotonically with height along the adiabat, so $T_b(\varphi) > T_t(\varphi)$ at $p_b$ and $p_t$;
- vanishing zonal wind at the top of the subcloud layer, $u(\varphi, p_b) = 0$, so $M(\varphi, p_b) = \Omega a^2\cos^2\varphi$;
- $M > 0$ throughout the layer, on the branch continuously connected to $M(\varphi, p_b)$.

Combining gradient-wind balance with the [Maxwell relation](../../../../Physics/thermodynamics-and-heat-transfer/macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md) $(\partial\alpha/\partial s)_p = (\partial T/\partial p)_s$ for specific volume $\alpha$ and integrating in pressure gives the tropopause angular momentum $M_t > 0$ through

$$
M_t^2 = \Omega^2 a^4\cos^4\varphi - \frac{a^2\cos^3\varphi}{\sin\varphi}\,\bigl(T_b - T_t\bigr)\,\frac{ds_b}{d\varphi} .
$$

Call such a balanced state with no meridional circulation locally admissible at $\varphi$ if its tropopause absolute vorticity $-\bigl(a^2\cos\varphi\bigr)^{-1}\partial M_t/\partial\varphi$ is nonnegative there (no inertial instability); since $M_t > 0$, this is $\partial(M_t^2)/\partial\varphi \le 0$.

**Theorem.** Let $s_b = s_b^{E}$ be the radiative–convective equilibrium distribution, and suppose the assumptions hold for it. Then the balanced no-overturning state is locally admissible at $\varphi$ if and only if

$$
\frac{d}{d\varphi}\left[\Omega^2 a^4\cos^4\varphi - \frac{a^2\cos^3\varphi}{\sin\varphi}\,\bigl(T_b - T_t\bigr)\,\frac{ds_b^{E}}{d\varphi}\right] \le 0 .
$$

In particular, if $s_b^{E}$ has a local maximum at $\varphi_m \in (0, \pi/2)$, admissibility at $\varphi_m$ holds if and only if

$$
\bigl(T_b - T_t\bigr)\,\left|\frac{d^2 s_b^{E}}{d\varphi^2}(\varphi_m)\right| \le 4\,\Omega^2 a^2\sin^2\varphi_m ,
$$

so when the curvature of the entropy maximum exceeds this bound, inertial instability excludes the prescribed no-overturning radiative–convective equilibrium state there, under these assumptions. For a family of maxima with $(T_b - T_t)\,|d^2 s_b^{E}/d\varphi^2(\varphi_m)|$ bounded below by a positive constant, the bound fails for all $\varphi_m$ close enough to the equator.

Proof sketch: gradient-wind balance differentiated in pressure is $(f + 2u\tan\varphi/a)\,\partial u/\partial p = a^{-1}(\partial\alpha/\partial\varphi)_p$, and $f + 2u\tan\varphi/a = 2M\sin\varphi/(a^2\cos^2\varphi)$ with $\partial u/\partial p = (a\cos\varphi)^{-1}\partial M/\partial p$. Under quasi-equilibrium the saturation entropy is $s_b(\varphi)$ at every free-tropospheric pressure, so $(\partial\alpha/\partial\varphi)_p = (\partial\alpha/\partial s)_p\,ds_b/d\varphi = (\partial T/\partial p)_s\,ds_b/d\varphi$ by the Maxwell relation from the enthalpy differential $dh = T\,ds + \alpha\,dp$, valid because composition is fixed; with variable total water, $\alpha$ would also depend on it and an extra term would appear. Integrating from $p_t$ to $p_b$ gives $\frac{\sin\varphi}{a^2\cos^3\varphi}\bigl(M_b^2 - M_t^2\bigr) = (T_b - T_t)\,ds_b/d\varphi$. At $\varphi_m$, $ds_b^{E}/d\varphi = 0$ removes every term except $-4\Omega^2a^4\cos^3\varphi_m\sin\varphi_m$ and the curvature term, and dividing by $a^2\cos^3\varphi_m/\sin\varphi_m > 0$ gives the bound.

Scope: the theorem only excludes the locally balanced state at rest. That the resulting circulation is thermally direct, conserves angular momentum aloft and extends across the equator, as in Plumb and Hou's dry threshold and Emanuel's moist generalization, requires global closures such as the [Held–Hou equal-area construction](../../hadley-circulation/held-hou-equal-area-closure.md); zonal asymmetries, eddy momentum fluxes and friction above the subcloud layer are neglected.

## Depends on

- [Equivalent potential temperature of moist air](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)
- [Maxwell relations for a simple compressible thermodynamic system](../../../../Physics/thermodynamics-and-heat-transfer/macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)

## Proof depends on

- [Maxwell relations for a simple compressible thermodynamic system](../../../../Physics/thermodynamics-and-heat-transfer/macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)

## Sources

- R. A. Plumb and A. Y. Hou, The Response of a Zonally Symmetric Atmosphere to Subtropical Thermal Forcing: Threshold Behavior, J. Atmos. Sci. 49 (1992), 1790–1799, [DOI:10.1175/1520-0469(1992)049<1790:TROAZS>2.0.CO;2](https://doi.org/10.1175/1520-0469%281992%29049%3C1790:TROAZS%3E2.0.CO;2)
- K. A. Emanuel, On Thermally Direct Circulations in Moist Atmospheres, J. Atmos. Sci. 52 (1995), 1529–1534, [DOI:10.1175/1520-0469(1995)052<1529:OTDCIM>2.0.CO;2](https://doi.org/10.1175/1520-0469%281995%29052%3C1529:OTDCIM%3E2.0.CO;2)
