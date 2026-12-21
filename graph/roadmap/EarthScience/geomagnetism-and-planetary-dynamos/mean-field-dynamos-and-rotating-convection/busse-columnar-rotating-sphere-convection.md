# Busse's columnar convection onset in a rapidly rotating sphere

Busse (1970) and Jones, Soward and Mussa (2000), as presented in Moffatt and Dormy (2019, Ch. 13, §13.2, pp. 357-363), state that in a rapidly rotating, self-gravitating fluid sphere, thermal convection sets in as thin columns aligned with the rotation axis, and that in viscous units the critical Rayleigh number grows like the Ekman number to the power minus four-thirds.

Let a Boussinesq fluid fill the sphere $r<r_o$, rotating with angular velocity $\Omega\hat{\mathbf{z}}$. The fluid has kinematic viscosity $\nu$, thermal diffusivity $\kappa$ and expansion coefficient $\alpha$. Gravity is $\mathbf{g}=-g_0(r/r_o)\hat{\mathbf{r}}$, and the static conduction temperature $T_0=-\tfrac12\beta{r^2}$ with $\beta>0$ is maintained by uniform internal heating. The boundary is impermeable, isothermal, and either no-slip or stress-free. Define:

$$
E=\frac{\nu}{\Omega{r_o^2}},\qquad\mathrm{Pr}=\frac{\nu}{\kappa},\qquad\mathrm{Ra}=\frac{\alpha\beta{g_0}r_o^5}{\nu\kappa}.
$$

Consider the linear stability of the conduction state to normal modes proportional to $e^{im\phi+\sigma{t}}$, and let $\mathrm{Ra}_c(E,\mathrm{Pr})$ be the smallest Rayleigh number at which some mode has $\mathrm{Re}\,\sigma=0$. Moffatt and Dormy (2019, Ch. 13, §13.2.1-13.2.2, pp. 360-363), crediting Busse (1970) and Jones, Soward and Mussa (2000), state that, at fixed $\mathrm{Pr}$, the onset has the asymptotic form below as $E\to0$:

$$
\mathrm{Ra}_c\sim{C_R}(\mathrm{Pr})\,E^{-4/3},\qquad{m_c}\sim{C_m}(\mathrm{Pr})\,E^{-1/3},\qquad|\mathrm{Im}\,\sigma_c|\sim{C_\omega}(\mathrm{Pr})\,\frac{\nu}{r_o^2}E^{-2/3}.
$$

Here $C_R$, $C_m$ and $C_\omega$ are positive constants that depend only on $\mathrm{Pr}$. The same source states that the critical mode is a prograde-drifting thermal Rossby wave, consisting of convection columns parallel to the rotation axis, with azimuthal width of order $E^{1/3}r_o$, located near a definite cylindrical radius.

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md)
- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Sources

- Busse, F. H. (1970). Thermal instabilities in rapidly rotating systems. *Journal of Fluid Mechanics* 44(3), pp. 441-460, [DOI:10.1017/s0022112070001921](https://doi.org/10.1017/s0022112070001921), credited for the local asymptotic onset as presented in Moffatt and Dormy (2019), Ch. 13, §13.2.1, pp. 360-361 (not read; unverified).
- Jones, C. A., Soward, A. M. and Mussa, A. I. (2000). The onset of thermal convection in a rapidly rotating sphere. *Journal of Fluid Mechanics* 405, pp. 157-179, [DOI:10.1017/s0022112099007235](https://doi.org/10.1017/s0022112099007235), credited for the global onset theory as presented in Moffatt and Dormy (2019), Ch. 13, §13.2.2, pp. 361-363 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge University Press, Ch. 13, §13.2 "Onset of thermal convection in a rotating spherical shell" (§13.2.1 "The Roberts–Busse localised asymptotic theory for small E" and §13.2.2 "The Soward–Jones global theory for the onset of spherical convection"), pp. 357-363, [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691) (not read; unverified).
