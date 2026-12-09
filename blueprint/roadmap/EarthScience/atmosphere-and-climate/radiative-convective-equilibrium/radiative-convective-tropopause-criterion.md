# Convective instability threshold and radiative–convective tropopause in a grey atmosphere

In a hydrostatic ideal-gas two-stream grey atmosphere whose optical depth increases as a power of pressure, the radiative-equilibrium lapse rate exceeds the dry adiabatic gradient in the lower atmosphere whenever the optical-depth exponent exceeds $4R/c_p$ and surface opacity exceeds a critical value.

Let $p_s > 0$, $\tau_0 > 0$, $n > 0$, and $0 < R < c_p$, and set $\kappa = R/c_p \in (0, 1)$. Suppose the flux optical depth follows the power law $\tau(p) = \tau_0 (p/p_s)^n$ on $(0, p_s]$, and suppose the pure radiative-equilibrium temperature $T_{\mathrm{rad}}(p) > 0$ obeys the [two-stream Eddington profile](eddington-grey-planetary-atmosphere.md) $T_{\mathrm{rad}}(p)^4 = \frac{1}{2}T_e^4(1 + \tau(p))$ with $T_e > 0$ and net top-of-atmosphere flux $F_0 = \sigma T_e^4 > 0$.

**Radiative lapse rate.** For every $p \in (0, p_s]$, the logarithmic radiative lapse rate is

$$
\nabla_{\mathrm{rad}}(p) = \frac{d\ln T_{\mathrm{rad}}}{d\ln p} = \frac{n\,\tau(p)}{4\bigl(1 + \tau(p)\bigr)}.
$$

**Convective instability threshold.** By the [Schwarzschild convective stability criterion](../../../Physics/astrophysics/stellar-energy-transport/schwarzschild-convection-criterion.md) and [Poisson's adiabatic relation](../potential-temperature-and-poisson-s-relation/poisson-temperature-ratio.md), the radiative-equilibrium profile is statically unstable ($\nabla_{\mathrm{rad}}(p) > \kappa$) at pressure $p \in (0, p_s]$ if and only if $n > 4\kappa$ and

$$
\tau(p) > \tau_c := \frac{4\kappa}{n - 4\kappa}.
$$

When $n \le 4\kappa$, $\nabla_{\mathrm{rad}}(p) < n/4 \le \kappa$ throughout $(0, p_s]$, so the interior remains statically stable even though the radiative surface jump persists.

**Radiative–convective tropopause matching.** When $n > 4\kappa$ and $\tau_0 > \tau_c$, there is a unique pressure $p_c = p_s (\tau_c/\tau_0)^{1/n} \in (0, p_s)$ below which ($p \in (p_c, p_s]$) radiative equilibrium is convectively unstable. In a radiative–convective equilibrium with no surface temperature jump ($T_s = T(p_s)$), a dry adiabatic troposphere $T(p) = T_t(p/p_t)^\kappa$ on $[p_t, p_s]$ joins continuously at a tropopause $p_t \in (0, p_s)$ (optical depth $\tau_t = \tau(p_t)$) to a radiative stratosphere $T_{\mathrm{rad}}(\tau)^4 = \frac{1}{2}T_e^4(1 + \tau)$ on $[0, \tau_t]$; integrating the [two-stream upward flux equation](schwarzschild-two-stream-equations.md) through the adiabatic troposphere from $\tau_0$ to $\tau_t$ and matching the stratospheric flux $I^+(\tau_t) = \frac{1}{2}F_0(2 + \tau_t)$ gives the implicit tropopause equation

$$
B_t\left(\frac{\tau_0}{\tau_t}\right)^{4\kappa/n} e^{-(\tau_0 - \tau_t)} + \int_{\tau_t}^{\tau_0} B_t\left(\frac{\tau}{\tau_t}\right)^{4\kappa/n} e^{-(\tau - \tau_t)}\,d\tau = \frac{F_0}{2}(2 + \tau_t), \qquad B_t = \frac{F_0}{2}(1 + \tau_t),
$$

whose solution determines the tropopause $\tau_t \in (0, \tau_c)$ (hence $p_t < p_c$, higher than the onset level $p_c$ because convection cools the surface and warms the upper troposphere).

## Depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](schwarzschild-two-stream-equations.md)
- [Radiative-equilibrium profile and surface temperature jump in a two-stream Eddington atmosphere](eddington-grey-planetary-atmosphere.md)
- [Poisson's relation for a reversible ideal-gas adiabat](../potential-temperature-and-poisson-s-relation/poisson-temperature-ratio.md)
- [Schwarzschild criterion for convective stability](../../../Physics/astrophysics/stellar-energy-transport/schwarzschild-convection-criterion.md)

## Proof depends on

- [Two-stream grey Schwarzschild equations for a planetary atmosphere](schwarzschild-two-stream-equations.md)
- [Radiative-equilibrium profile and surface temperature jump in a two-stream Eddington atmosphere](eddington-grey-planetary-atmosphere.md)
- [Poisson's relation for a reversible ideal-gas adiabat](../potential-temperature-and-poisson-s-relation/poisson-temperature-ratio.md)
- [Buoyancy acceleration of a displaced dry parcel](../static-stability-of-a-dry-atmosphere/potential-temp-buoyancy-accel.md)
- [Schwarzschild criterion for convective stability](../../../Physics/astrophysics/stellar-energy-transport/schwarzschild-convection-criterion.md)

## Sources

- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 4.3, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 18.6, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- S. Manabe and R. F. Strickler, *Thermal equilibrium of the atmosphere with a convective adjustment*, J. Atmos. Sci. 21(4) (1964), 361–385, [DOI:10.1175/1520-0469(1964)021<0361:TEOTAW>2.0.CO;2](https://doi.org/10.1175/1520-0469(1964)021<0361:TEOTAW>2.0.CO;2).
