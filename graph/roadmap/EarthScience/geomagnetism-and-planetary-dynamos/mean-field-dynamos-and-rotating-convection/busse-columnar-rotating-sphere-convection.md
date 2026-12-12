# Busse's columnar convection onset in a rapidly rotating sphere

In a rapidly rotating, self-gravitating fluid sphere, thermal convection sets in as thin columns aligned with the rotation axis. In viscous units, the critical Rayleigh number grows like the Ekman number to the power minus four-thirds.

## Statement

Let a Boussinesq fluid fill the sphere $r<r_o$, rotating with angular velocity $\Omega\hat{\mathbf{z}}$. The fluid has kinematic viscosity $\nu$, thermal diffusivity $\kappa$ and expansion coefficient $\alpha$. Gravity is $\mathbf{g}=-g_0(r/r_o)\hat{\mathbf{r}}$, and the static conduction temperature $T_0=-\tfrac12\beta{r^2}$ with $\beta>0$ is maintained by uniform internal heating. The boundary is impermeable, isothermal, and either no-slip or stress-free. Define:

$$
E=\frac{\nu}{\Omega{r_o^2}},\qquad\mathrm{Pr}=\frac{\nu}{\kappa},\qquad\mathrm{Ra}=\frac{\alpha\beta{g_0}r_o^5}{\nu\kappa}.
$$

Consider the linear stability of the conduction state to normal modes proportional to $e^{im\phi+\sigma{t}}$, and let $\mathrm{Ra}_c(E,\mathrm{Pr})$ be the smallest Rayleigh number at which some mode has $\mathrm{Re}\,\sigma=0$. Then, at fixed $\mathrm{Pr}$, the onset has the asymptotic form below as $E\to0$:

$$
\mathrm{Ra}_c\sim{C_R}(\mathrm{Pr})\,E^{-4/3},\qquad{m_c}\sim{C_m}(\mathrm{Pr})\,E^{-1/3},\qquad|\mathrm{Im}\,\sigma_c|\sim{C_\omega}(\mathrm{Pr})\,\frac{\nu}{r_o^2}E^{-2/3}.
$$

Here $C_R$, $C_m$ and $C_\omega$ are positive constants that depend only on $\mathrm{Pr}$. The critical mode is a prograde-drifting thermal Rossby wave. It consists of convection columns parallel to the rotation axis, with azimuthal width of order $E^{1/3}r_o$, located near a definite cylindrical radius.

## Remarks

The Taylor–Proudman constraint, a consequence of the vorticity equation at small Rossby number, suppresses variation along the axis. Convection is therefore possible only through the weak axial stretching that the sloping spherical boundary imposes, a mechanism Busse identified in the annulus model. The leading constants come from a global WKB analysis with a complex turning point, carried out by Jones, Soward and Mussa. That analysis corrected the earlier local estimate of the critical cylindrical radius.

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md)
- [Vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [Vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Sources

- Busse, F. H. (1970). Thermal instabilities in rapidly rotating systems. *Journal of Fluid Mechanics* 44.
- Jones, C. A., Soward, A. M. and Mussa, A. I. (2000). The onset of thermal convection in a rapidly rotating sphere. *Journal of Fluid Mechanics* 405.
