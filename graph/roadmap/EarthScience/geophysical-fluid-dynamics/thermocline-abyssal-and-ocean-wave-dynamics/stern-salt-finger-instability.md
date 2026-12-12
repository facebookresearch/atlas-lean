# Stern's salt-finger instability theorem

A statically stable layer of warm salty water over cold fresh water is linearly unstable to salt fingers exactly when its density ratio lies between one and the ratio of heat to salt diffusivities.

## Statement

Consider an unbounded Boussinesq fluid with linear equation of state $\rho=\rho_0(1-\alpha T+\beta_SS)$, $\alpha,\beta_S>0$, kinematic viscosity $\nu>0$, thermal diffusivity $\kappa_T>0$ and salt diffusivity $\kappa_S$ with $0<\kappa_S<\kappa_T$. The basic state is at rest with uniform vertical gradients $\bar T_z>0$ and $\bar S_z>0$ (warm salty water above cold fresh water) and is statically stable, $\partial\bar\rho/\partial z<0$, i.e.

$$
R_\rho=\frac{\alpha\bar T_z}{\beta_S\bar S_z}>1 .
$$

Then the linearized equations for perturbations proportional to $e^{i(kx+ly+mz)+st}$ admit a mode with $\operatorname{Re}s>0$ if and only if

$$
1<R_\rho<\frac{\kappa_T}{\kappa_S}.
$$

The unstable modes are non-oscillatory ($s$ real), and as $R_\rho\to\kappa_T/\kappa_S$ from below the instability is carried by vertically elongated cells (salt fingers) with $m=0$ and horizontal wavenumber tending to zero. The criterion is independent of $\nu$. Physically, heat diffuses laterally out of a sinking parcel faster than salt, so the parcel becomes denser than its surroundings and continues to sink.

## Depends on

- [Brunt–Väisälä frequency of a stratified ocean](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-sq-sign-ocean.md)

## Proof depends on

None.

## Sources

- M. E. Stern, The salt-fountain and thermohaline convection, Tellus 12 (1960).
- P. G. Baines and A. E. Gill, On thermohaline convection with linear gradients, Journal of Fluid Mechanics 37 (1969).
- J. S. Turner, Buoyancy Effects in Fluids, Cambridge University Press, 1973.
