# Continuous collision–coalescence drop growth equation

**Theorem.** A collector drop of radius $R$ falling at terminal speed $v(R)$ through cloud water of content $w_L$ with collection efficiency $E$ grows as $dR/dt = E w_L v(R)/(4\rho_l)$; in the Stokes fall-speed model this rate overtakes diffusional growth at exactly one radius $R_c$.

Let a collector drop of radius $R > 0$ and liquid density $\rho_l > 0$ fall at terminal speed $v(R) > 0$ relative to still air through cloud droplets uniformly distributed with liquid water content $w_L > 0$ (mass per unit volume), with radii $r \ll R$ and fall speeds negligible against $v(R)$. Let $E > 0$ be the collection efficiency (collision times coalescence), taken constant, and treat collection as continuous.

**Growth equation.** Under these small-target assumptions the drop sweeps the volume $\pi R^2 v(R)$ per unit time, the correction $(R + r)^2 \approx R^2$ being neglected, and collects mass at the rate $dM/dt = E\pi R^2 v(R)\,w_L$. With $M = \tfrac43\pi R^3\rho_l$, $dM/dt = 4\pi R^2\rho_l\,dR/dt$, so

$$
\frac{dR}{dt} = \frac{E\,w_L\,v(R)}{4\rho_l},
$$

which increases with $R$ wherever $v$ does.

**Crossover in the Stokes model.** At supersaturation $s > 0$, [diffusional growth](maxwell-mason-diffusional-droplet-growth.md) gives $dR/dt = G s/R$ with $G > 0$, decreasing in $R$. In the power-law model $v(R) = k_1 R^2$, from balancing [Stokes drag](../../../../Physics/fluid-mechanics/stokes-settling-velocity/stokes-flow-past-a-sphere.md) $6\pi\mu R v$ against the weight $\tfrac43\pi R^3\rho_l g$ (air buoyancy neglected), $k_1 = 2\rho_l g/(9\mu)$ with air viscosity $\mu > 0$. The ratio of collection to diffusion rates is then $E w_L k_1 R^3/(4\rho_l G s)$, strictly increasing from $0$ to $\infty$, so within this model the rates are equal at exactly one radius

$$
R_c = \left(\frac{4\rho_l G s}{E w_L k_1}\right)^{1/3},
$$

with diffusion faster for $R < R_c$ and collection faster for $R > R_c$.

**Physical validity.** Stokes' law needs a small drop Reynolds number, $2\rho_{\mathrm{air}} R\,v(R)/\mu \ll 1$, and the small, slow-target assumptions above. The crossover is physical only if $R_c$ lies in that range: since $R_c \propto E^{-1/3}$, a small enough collection efficiency moves it beyond the Stokes regime, where the actual fall-speed law must be used instead.

## Depends on

- [Maxwell–Mason diffusional droplet growth and size-spectrum narrowing](maxwell-mason-diffusional-droplet-growth.md)
- [Stokes flow past a sphere](../../../../Physics/fluid-mechanics/stokes-settling-velocity/stokes-flow-past-a-sphere.md)

## Proof depends on

- [Maxwell–Mason diffusional droplet growth and size-spectrum narrowing](maxwell-mason-diffusional-droplet-growth.md)
- [Stokes flow past a sphere](../../../../Physics/fluid-mechanics/stokes-settling-velocity/stokes-flow-past-a-sphere.md)

## Sources

- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 8
- H. R. Pruppacher and J. D. Klett, Microphysics of Clouds and Precipitation, 2nd ed., Springer (2010), Section 15.1, [DOI:10.1007/978-0-306-48100-0](https://doi.org/10.1007/978-0-306-48100-0)
