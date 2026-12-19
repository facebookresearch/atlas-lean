# Kelvin curvature equation for spherical water droplets

**Theorem.** A pure water droplet of radius $r > 0$ is in equilibrium with vapor at saturation ratio $e_r/e_s(T) = \exp(2\sigma/(\rho_l R_v T r))$, which exceeds $1$ and decreases strictly to $1$ as $r \to \infty$; at a given supersaturation the equilibrium radius is the critical, unstable one.

Let $T > 0$ be the uniform temperature, $\sigma > 0$ the constant surface tension of water against air, $\rho_l > 0$ the density of incompressible liquid water, $R_v > 0$ the gas constant of water vapor, and $e_s(T) > 0$ the [saturation vapor pressure](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md) over a flat surface. Model vapor as an ideal gas, neglect the specific volume of liquid against that of vapor, and neglect any solute.

**Statement.** For vapor at saturation ratio $S = e/e_s(T) > 1$, condensing a volume $V$ of liquid changes the bulk free energy by $V\,\Delta G_v$ with $\Delta G_v = -\rho_l R_v T\ln S < 0$, so a droplet of radius $r$ has the spherical-capillarity formation free energy $W(r) = \tfrac43\pi r^3\Delta G_v + 4\pi r^2\sigma$. By the [critical nucleus radius theorem](../../../../Chemistry/chemical-thermodynamics/homogeneous-nucleation/critical-radius-and-barrier.md), $W$ is stationary only at

$$
r_\ast = -\frac{2\sigma}{\Delta G_v} = \frac{2\sigma}{\rho_l R_v T\ln S},
$$

where it has its unique maximum, so this equilibrium is unstable. Inverting, the equilibrium vapor pressure over a droplet of radius $r$ is

$$
\frac{e_r}{e_s(T)} = \exp\!\left(\frac{a}{r}\right), \qquad a = \frac{2\sigma}{\rho_l R_v T} > 0 .
$$

Hence $e_r > e_s(T)$ for every $r > 0$, $e_r$ is strictly decreasing in $r$, and $e_r/e_s(T) \to 1$ as $r \to \infty$.

**Proof.** Apply the critical-radius theorem with interfacial energy $\sigma$ and $\Delta G_v = -\rho_l R_v T\ln S$ to obtain $r_\ast$; solving $r_\ast = r$ for $S$ gives $S = \exp(a/r)$. Monotonicity is that of $r \mapsto a/r$.

Near $273\ \mathrm{K}$, with $\sigma \approx 0.0756\ \mathrm{N\,m^{-1}}$, $a \approx 1.2\ \mathrm{nm}$, so a droplet of radius $0.1\ \mu\mathrm{m}$ needs a supersaturation near $1.2\%$.

## Depends on

- [Saturation vapour pressure strictly increases with temperature](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md)
- [Critical nucleus radius and homogeneous nucleation barrier](../../../../Chemistry/chemical-thermodynamics/homogeneous-nucleation/critical-radius-and-barrier.md)

## Proof depends on

- [Critical nucleus radius and homogeneous nucleation barrier](../../../../Chemistry/chemical-thermodynamics/homogeneous-nucleation/critical-radius-and-barrier.md)

## Sources

- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 6
- H. R. Pruppacher and J. D. Klett, Microphysics of Clouds and Precipitation, 2nd ed., Springer (2010), Sections 6.4 and 7.1.1.3, [DOI:10.1007/978-0-306-48100-0](https://doi.org/10.1007/978-0-306-48100-0)
