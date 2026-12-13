# Held–Hou equal-area closure for the axisymmetric Hadley cell

The Held–Hou closure determines both the equatorial potential temperature and poleward boundary $\varphi_H$ of a steady axisymmetric Hadley cell by imposing temperature continuity at $\varphi_H$ and zero net diabatic heating integrated over the closed cell.

Let $\Omega, a, g, H, \theta_0, \Delta_H > 0$, let $\theta_M(\varphi)$ be the [angular-momentum-conserving potential-temperature profile](axisymmetric-angular-momentum-thermal-wind.md), and prescribe a small-angle Newtonian radiative-equilibrium potential-temperature profile $\theta_E(\varphi)$:

$$
\theta_M(\varphi) = \theta_M(0) - \theta_0\,\frac{\Omega^2 a^2}{2 g H}\,\varphi^4, \qquad \theta_E(\varphi) = \theta_{E0} - \theta_0 \Delta_H \varphi^2,
$$

where $\Delta_H > 0$ measures the fractional equator-to-pole radiative-equilibrium temperature contrast and $\theta_{E0} > 0$.

A pair $(\theta_M(0), \varphi_H)$ with $\varphi_H > 0$ satisfies the **Held–Hou equal-area closure** if the cell matches radiative equilibrium continuously at its poleward edge and has zero net vertically and meridionally integrated Newtonian heating $(\theta_E - \theta_M)/\tau$ over $[0, \varphi_H]$:

$$
\theta_M(\varphi_H) = \theta_E(\varphi_H), \qquad \int_0^{\varphi_H} \bigl(\theta_M(\varphi) - \theta_E(\varphi)\bigr)\,d\varphi = 0.
$$

Poleward of $\varphi_H$, the axisymmetric model sits in radiative equilibrium ($\theta = \theta_E$, zero meridional overturning), while equatorward of $\varphi_H$ the equal-area condition balances tropical diabatic heating ($\theta_M < \theta_E$) against subtropical radiative cooling ($\theta_M > \theta_E$).

## Depends on

- [Angular-momentum-conserving potential-temperature profile of a Hadley cell](axisymmetric-angular-momentum-thermal-wind.md)

## Proof depends on

None.

## Sources

- I. M. Held and A. Y. Hou, *Nonlinear axially symmetric circulations in a nearly inviscid atmosphere*, J. Atmos. Sci. 37(3) (1980), 515–533, Section 3, [DOI:10.1175/1520-0469(1980)037<0515:NASCIA>2.0.CO;2](https://doi.org/10.1175/1520-0469(1980)037<0515:NASCIA>2.0.CO;2).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 14.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
