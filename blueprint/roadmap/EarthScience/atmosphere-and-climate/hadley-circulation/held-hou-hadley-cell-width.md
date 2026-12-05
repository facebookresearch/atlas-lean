# Held–Hou formula for the meridional width of the Hadley cell

In the small-angle Boussinesq Held–Hou model, continuity and equal-area energy conservation uniquely determine the Hadley-cell poleward boundary $\varphi_H = \sqrt{5 g H \Delta_H / (3 \Omega^2 a^2)}$, equatorial cooling, and the tropical heating-to-cooling crossover latitude $\varphi_H / \sqrt{5}$.

Let $\Omega, a, g, H, \theta_0, \Delta_H > 0$, set $A = \Omega^2 a^2 / (2 g H) > 0$, and let $(\theta_M(0), \varphi_H)$ with $\varphi_H > 0$ satisfy the [Held–Hou equal-area closure](held-hou-equal-area-closure.md) for the [angular-momentum-conserving profile](axisymmetric-angular-momentum-thermal-wind.md) $\theta_M(\varphi) = \theta_M(0) - \theta_0 A \varphi^4$ and radiative equilibrium $\theta_E(\varphi) = \theta_{E0} - \theta_0 \Delta_H \varphi^2$.

**Unique cell width.** Continuity at $\varphi_H$ fixes the normalized equatorial offset $C = (\theta_M(0) - \theta_{E0})/\theta_0$, and the equal-area integral yields a single equation for $\varphi_H^2$:

$$
C = A\varphi_H^4 - \Delta_H \varphi_H^2, \qquad C\varphi_H - \frac{1}{5}A\varphi_H^5 + \frac{1}{3}\Delta_H \varphi_H^3 = 0 \implies \frac{4}{5}A\varphi_H^2 = \frac{2}{3}\Delta_H.
$$

Solving for $\varphi_H > 0$ gives the unique positive **Held–Hou Hadley cell width**

$$
\varphi_H = \sqrt{\frac{5\,g\,H\,\Delta_H}{3\,\Omega^2\,a^2}}.
$$

**Equatorial cooling and heating sign.** The equatorial temperature anomaly is strictly negative,

$$
\theta_M(0) - \theta_E(0) = -\frac{1}{6}\theta_0 \Delta_H \varphi_H^2 = -\frac{5\,g\,H\,\Delta_H^2}{18\,\Omega^2\,a^2}\,\theta_0 < 0,
$$

and the temperature difference factors on $[0, \varphi_H]$ as

$$
\theta_M(\varphi) - \theta_E(\varphi) = \theta_0 A\bigl(\varphi_H^2 - \varphi^2\bigr)\!\left(\varphi^2 - \frac{\varphi_H^2}{5}\right),
$$

which changes sign uniquely inside $(0, \varphi_H)$ at $\varphi_* = \varphi_H / \sqrt{5}$: the atmosphere experiences net heating ($\theta_M < \theta_E$, ascent) on $[0, \varphi_H/\sqrt{5})$ and net cooling ($\theta_M > \theta_E$, subsidence) on $(\varphi_H/\sqrt{5}, \varphi_H)$.

For Earth-like values ($g = 9.81\,\mathrm{m\,s^{-2}}$, $H = 10\,\mathrm{km}$, $\Delta_H = 1/3$, $\Omega a \approx 465\,\mathrm{m\,s^{-1}}$), the formula yields $\varphi_H \approx 0.50\,\mathrm{rad} \approx 29^\circ$.

## Depends on

- [Angular-momentum-conserving potential-temperature profile of a Hadley cell](axisymmetric-angular-momentum-thermal-wind.md)
- [Held–Hou equal-area closure for the axisymmetric Hadley cell](held-hou-equal-area-closure.md)

## Proof depends on

- [Angular-momentum-conserving potential-temperature profile of a Hadley cell](axisymmetric-angular-momentum-thermal-wind.md)
- [Held–Hou equal-area closure for the axisymmetric Hadley cell](held-hou-equal-area-closure.md)

## Sources

- I. M. Held and A. Y. Hou, *Nonlinear axially symmetric circulations in a nearly inviscid atmosphere*, J. Atmos. Sci. 37(3) (1980), 515–533, Section 3, [DOI:10.1175/1520-0469(1980)037<0515:NASCIA>2.0.CO;2](https://doi.org/10.1175/1520-0469(1980)037<0515:NASCIA>2.0.CO;2).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 14.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
