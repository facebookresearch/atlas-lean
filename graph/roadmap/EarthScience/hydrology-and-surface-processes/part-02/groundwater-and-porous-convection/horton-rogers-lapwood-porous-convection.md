# Horton–Rogers–Lapwood Porous Convection Threshold

Horton and Rogers (1945) and Lapwood (1948) state that the conductive state of a horizontal saturated porous layer heated from below is stable to all infinitesimal disturbances exactly when the Rayleigh–Darcy number is at most $4\pi^2$, and that the first unstable mode has dimensionless wavenumber $\pi$.

Consider a saturated porous layer $0<z<D$ of infinite horizontal extent under the Darcy–Boussinesq equations. The parameters are the permeability $K>0$, the fluid viscosity $\mu$, the reference density $\rho_0$, the thermal expansion coefficient $\beta_T>0$, gravity $g$ acting in the $-z$ direction, and the effective thermal diffusivity $\kappa_m>0$, defined as the medium conductivity divided by the fluid heat capacity per unit volume. Both boundaries are impermeable and isothermal, at temperature $T_0+\Delta T$ on $z=0$ and $T_0$ on $z=D$, with $\Delta T>0$. Define

$$\mathrm{Ra}_D=\frac{\rho_0g\beta_T\Delta T\,K\,D}{\mu\,\kappa_m}.$$

Scale lengths by $D$, the temperature perturbation by $\Delta T$, velocity by $\kappa_m/D$ and time so that the heat-capacity ratio is $1$. Lapwood (1948) and Nield and Bejan (2017, §6.1) state that normal-mode perturbations of the conductive state proportional to $\sin(j\pi z)e^{i(kx+ly)+\sigma t}$, with $j\in\mathbb{Z}_{>0}$ and horizontal wavenumber $a=\sqrt{k^2+l^2}>0$, then have real growth rates

$$\sigma=\frac{\mathrm{Ra}_D\,a^2}{j^2\pi^2+a^2}-\left(j^2\pi^2+a^2\right).$$

Horton and Rogers (1945) give the critical value $4\pi^2$, and Lapwood (1948) gives the neutral curve and the critical mode. Nield and Bejan (2017, §6.1) state that, consequently, the following hold.

- The principle of exchange of stabilities holds.
- The neutral curve is $\mathrm{Ra}_D=(j^2\pi^2+a^2)^2/a^2$.
- The conductive state is linearly stable if and only if $\mathrm{Ra}_D\leq4\pi^2$.
- At the critical value $\mathrm{Ra}_D=4\pi^2$ the marginal mode is $j=1$, $a=\pi$.

Straughan (2004, §4.2.1, pp. 64-69) states that the energy method gives global nonlinear stability in the $L^2$ norm for $\mathrm{Ra}_D<4\pi^2$, so that the linear and nonlinear thresholds coincide.

## Depends on

- [Darcy law with intrinsic permeability and hydraulic head](../../../../Physics/fluid-mechanics/porous-media/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)
- [Boussinesq nondimensionalization and the Rayleigh number](../../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Proof depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Sources

- C. W. Horton and F. T. Rogers, Convection currents in a porous medium, *Journal of Applied Physics* 16 (1945), no. 6, pp. 367-370, [DOI:10.1063/1.1707601](https://doi.org/10.1063/1.1707601), at the linear stability analysis of a porous layer heated from below, for the critical value $4\pi^2$ (not read; unverified).
- E. R. Lapwood, Convection of a fluid in a porous medium, *Proceedings of the Cambridge Philosophical Society* 44 (1948), no. 4, pp. 508-521, [DOI:10.1017/s030500410002452x](https://doi.org/10.1017/s030500410002452x), at the normal-mode analysis with impermeable isothermal boundaries, for the growth rates, the neutral curve and the critical mode $j=1$, $a=\pi$ (not read; unverified).
- D. A. Nield and A. Bejan, *Convection in Porous Media*, 5th ed., Springer (2017), [DOI:10.1007/978-3-319-49562-0](https://doi.org/10.1007/978-3-319-49562-0), Chapter 6, Internal Natural Convection: Heating from Below, §6.1, the Horton–Rogers–Lapwood problem, for the scaling, the definition of $\mathrm{Ra}_D$ and the linear results (not read; unverified).
- B. Straughan, *The Energy Method, Stability, and Nonlinear Convection*, 2nd ed., Springer (2004), [DOI:10.1007/978-0-387-21740-6](https://doi.org/10.1007/978-0-387-21740-6), §3.4.1, The Darcy equations, p. 56, for the Darcy–Boussinesq equations, and §4.2.1, The Bénard problem for the Darcy equations, pp. 64-69, for the global nonlinear stability in $L^2$ for $\mathrm{Ra}_D<4\pi^2$ (not read; unverified).
