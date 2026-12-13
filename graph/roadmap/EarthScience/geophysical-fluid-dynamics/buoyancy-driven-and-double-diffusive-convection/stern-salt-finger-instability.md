# Stern's salt-finger double-diffusive instability

A fluid layer that is statically stable in density, with warm salty water overlying cooler fresher water, is linearly unstable whenever the density ratio lies below the ratio of thermal to haline diffusivities.

Consider an unbounded Boussinesq fluid with linear equation of state $\rho = \rho_0(1 - \alpha T + \beta S)$ ($\alpha, \beta > 0$), kinematic viscosity $\nu > 0$, thermal diffusivity $\kappa_T > 0$, and salt diffusivity $\kappa_S > 0$ satisfying $\tau = \kappa_S/\kappa_T < 1$. Let the basic rest state have uniform positive vertical gradients $\bar{T}_z > 0$ and $\bar{S}_z > 0$ (warm salty water over cold fresh water) with density ratio $R_\rho = \alpha\bar{T}_z / (\beta\bar{S}_z) > 1$, so the net background stratification $N^2 = g(\alpha\bar{T}_z - \beta\bar{S}_z) > 0$ is statically stable. Linearized normal modes proportional to $\exp(i\mathbf{k} \cdot \mathbf{x} + \sigma t)$ with total wavenumber $K = |\mathbf{k}| > 0$ and horizontal wavenumber $k_h > 0$ satisfy the cubic dispersion relation

$$
(\sigma + \nu K^2)(\sigma + \kappa_T K^2)(\sigma + \kappa_S K^2) + g\,\frac{k_h^2}{K^2}\Big(\alpha\bar{T}_z(\sigma + \kappa_S K^2) - \beta\bar{S}_z(\sigma + \kappa_T K^2)\Big) = 0.
$$

There exists an exponentially growing mode ($\operatorname{Re}\sigma > 0$) if and only if

$$
1 < R_\rho < \frac{1}{\tau} = \frac{\kappa_T}{\kappa_S},
$$

and onset occurs through a real eigenvalue passing through $\sigma = 0$ (exchange of stabilities) for vertically elongated elevator modes ($k_z = 0$, $k_h = K > 0$) whose marginal curve is $K^4 = \frac{g\beta\bar{S}_z}{\nu\kappa_S}(1 - \tau R_\rho)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. E. Stern, *The "salt-fountain" and thermohaline convection*, Tellus 12(2) (1960), 172–175, eqs. (1)–(6), [DOI:10.1111/j.2153-3490.1960.tb01295.x](https://doi.org/10.1111/j.2153-3490.1960.tb01295.x).
- P. G. Baines and A. E. Gill, *On thermohaline convection with linear gradients*, J. Fluid Mech. 37(2) (1969), 289–306, Section 2, pp. 290–295, [DOI:10.1017/s0022112069000553](https://doi.org/10.1017/s0022112069000553).
- J. S. Turner, *Buoyancy Effects in Fluids*, Cambridge University Press (1973), Chapter 8, Section 8.1, [DOI:10.1017/cbo9780511608827](https://doi.org/10.1017/cbo9780511608827).
