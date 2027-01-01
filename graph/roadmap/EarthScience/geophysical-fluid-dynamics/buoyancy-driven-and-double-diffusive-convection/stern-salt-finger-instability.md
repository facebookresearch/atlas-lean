# Stern's salt-finger double-diffusive instability

Stern (1960) states that a fluid layer that is statically stable in density, with warm salty water overlying cooler fresher water, is linearly unstable whenever the density ratio lies below the ratio of thermal to haline diffusivities.

Consider an unbounded Boussinesq fluid with linear equation of state $\rho = \rho_0(1 - \alpha T + \beta S)$ ($\alpha, \beta > 0$), gravity $g > 0$, kinematic viscosity $\nu > 0$, thermal diffusivity $\kappa_T > 0$, and salt diffusivity $\kappa_S > 0$ satisfying $\tau = \kappa_S/\kappa_T < 1$. Let the basic rest state have uniform positive vertical gradients $\bar{T}_z > 0$ and $\bar{S}_z > 0$ (warm salty water over cold fresh water) with density ratio $R_\rho = \alpha\bar{T}_z / (\beta\bar{S}_z) > 1$, so the net background stratification $N^2 = g(\alpha\bar{T}_z - \beta\bar{S}_z) > 0$ is statically stable. Linearized normal modes proportional to $\exp(i\mathbf{k} \cdot \mathbf{x} + \sigma t)$, with wavevector $\mathbf{k} = (k, l, m) \neq \mathbf{0}$, vertical wavenumber $m$, total wavenumber $K = |\mathbf{k}|$ and horizontal wavenumber $k_h = (k^2 + l^2)^{1/2}$, satisfy the dispersion relation $(\sigma + \nu K^2)\,\Delta(\sigma) = 0$. The first factor belongs to the transverse modes, which have a horizontal velocity perpendicular to $\mathbf{k}$ and no vertical velocity, temperature or salinity perturbation; they decay. The second factor is the cubic

$$
\Delta(\sigma) = (\sigma + \nu K^2)(\sigma + \kappa_T K^2)(\sigma + \kappa_S K^2) + g\,\frac{k_h^2}{K^2}\Big(\alpha\bar{T}_z(\sigma + \kappa_S K^2) - \beta\bar{S}_z(\sigma + \kappa_T K^2)\Big).
$$

Stern (1960, eqs. (1)–(6)), Baines and Gill (1969, Section 2, pp. 290–295) and Turner (1973, Chapter 8, Section 8.1) state that:

1. there is a normal mode with $\operatorname{Re}\sigma > 0$ if and only if

    $$
    1 < R_\rho < \frac{1}{\tau} = \frac{\kappa_T}{\kappa_S};
    $$

2. every normal mode with $\operatorname{Re}\sigma > 0$ has $\operatorname{Im}\sigma = 0$ (exchange of stabilities), and when $R_\rho < \kappa_T/\kappa_S$ there is a growing vertically elongated elevator mode ($m = 0$);
3. as $R_\rho$ increases to $\kappa_T/\kappa_S$ with $\bar{S}_z$ and the constants $g, \beta, \nu, \kappa_T, \kappa_S$ fixed, the wavenumbers of all growing modes tend to $0$: for every $\delta > 0$ there is $\eta > 0$ such that $\kappa_T/\kappa_S - \eta < R_\rho < \kappa_T/\kappa_S$ implies $K^2 < \delta$ for every mode with $\operatorname{Re}\sigma > 0$.

## Remarks

- Baines and Gill (1969, Section 2, pp. 290–295) state the marginal curve of the elevator modes ($m = 0$, $k_h = K > 0$, $\sigma = 0$): $K^4 = \frac{g\beta\bar{S}_z}{\nu\kappa_S}(1 - \tau R_\rho)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. E. Stern, *The "salt-fountain" and thermohaline convection*, Tellus 12(2) (1960), 172–175, [DOI:10.1111/j.2153-3490.1960.tb01295.x](https://doi.org/10.1111/j.2153-3490.1960.tb01295.x), eqs. (1)–(6) (not read; unverified).
- P. G. Baines and A. E. Gill, *On thermohaline convection with linear gradients*, J. Fluid Mech. 37(2) (1969), 289–306, [DOI:10.1017/s0022112069000553](https://doi.org/10.1017/s0022112069000553), Section 2, pp. 290–295 (not read; unverified).
- J. S. Turner, *Buoyancy Effects in Fluids*, Cambridge University Press (1973), [DOI:10.1017/cbo9780511608827](https://doi.org/10.1017/cbo9780511608827), Chapter 8, Section 8.1 (not read; unverified).
