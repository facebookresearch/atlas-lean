# Transcritical bifurcation with inducible defence

This page asks when predators can invade a prey-only population in a nondimensional predator–prey model in which prey induce a defence against predators. The half-saturation constant $m$ serves as the bifurcation parameter at the prey-only equilibrium.

In nondimensional form, prey $u$ grows logistically. Predators $v$ consume prey through a Holling type II response, but prey induce a defence that lowers the attack rate by the factor $1-\frac{\omega v}{\phi+v}$, which increases with predator density, with $0\le\omega<1$:

$$
\dot u=u\Big[(1-u)-\frac{(1-\frac{\omega v}{\phi+v})v}{m+(1-\frac{\omega v}{\phi+v})u}\Big],\qquad
\dot v=v\Big[\frac{\xi(1-\frac{\omega v}{\phi+v})u}{m+(1-\frac{\omega v}{\phi+v})u}-\delta\Big],
$$

with $m,\phi,\xi,\delta>0$. Here $t$ is time and the dot denotes $d/dt$. The functions $u(t)\ge0$ and $v(t)\ge0$ are the prey and predator densities. The parameter $\omega$ is the level of defence, and $\phi$ is the predator density at which the defence reaches half of its maximum $\omega$. The parameter $m$ is the half-saturation constant of the functional response, $\xi$ is the predator's biomass conversion rate, and $\delta$ is the predator's death rate.

The prey-only equilibrium is $E_1=(1,0)$. The predator's invasion rate at $E_1$ is the per-capita growth rate $\dot v/v$ of a small predator population at $E_1$. A coexistence equilibrium $E^*=(u^*,v^*)$ is an equilibrium of the system with $u^*>0$ and $v^*>0$.

**Theorem.** At the prey-only equilibrium $E_1=(1,0)$ the predator's invasion rate is $\frac{\xi}{m+1}-\delta$. Assume $\xi > \delta$ (otherwise $\frac{\xi}{m+1} - \delta < 0$ for every $m > 0$ and predators never invade). Taking the half-saturation constant $m$ as bifurcation parameter, $E_1$ undergoes a transcritical bifurcation at $m_{tc}=\frac\xi\delta-1$: predators cannot invade for $m>m_{tc}$ and can for $m<m_{tc}$, where a coexistence equilibrium $E^*$ appears.

## Proof sketch

The defence factor equals $1$ at $v=0$, so it does not affect invasion at $E_1$. There the Jacobian is triangular, with eigenvalues $-1$ and $\xi/(m+1)-\delta$, and the second eigenvalue crosses zero at $m_{tc}$. Sotomayor's conditions confirm a transcritical bifurcation.

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2, Theorem 2.1, <https://doi.org/10.48550/arXiv.2411.10551>.
