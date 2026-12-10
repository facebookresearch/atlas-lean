# Hopf bifurcation with inducible defence

This page asks where the coexistence equilibrium of a nondimensional predator–prey model with inducible prey defence loses stability through oscillations. The half-saturation constant $m$ serves as the bifurcation parameter.

In nondimensional form, prey $u$ grows logistically. Predators $v$ consume prey through a Holling type II response, but prey induce a defence that lowers the attack rate by the factor $1-\frac{\omega v}{\phi+v}$, which increases with predator density, with $0\le\omega<1$:

$$
\dot u=u\Big[(1-u)-\frac{(1-\frac{\omega v}{\phi+v})v}{m+(1-\frac{\omega v}{\phi+v})u}\Big],\qquad
\dot v=v\Big[\frac{\xi(1-\frac{\omega v}{\phi+v})u}{m+(1-\frac{\omega v}{\phi+v})u}-\delta\Big],
$$

with $m,\phi,\xi,\delta>0$. Here $t$ is time and the dot denotes $d/dt$. The functions $u(t)\ge0$ and $v(t)\ge0$ are the prey and predator densities. The parameter $\omega$ is the level of defence, and $\phi$ is the predator density at which the defence reaches half of its maximum $\omega$. The parameter $m$ is the half-saturation constant of the functional response, $\xi$ is the predator's biomass conversion rate, and $\delta$ is the predator's death rate. The other parameters stay fixed while $m$ varies.

The coexistence equilibrium $E^*=(u^*,v^*)$ is an equilibrium of the system with $u^*>0$ and $v^*>0$. It is feasible when such a point exists for the given parameters. The Jacobian of the right-hand side at $E^*$ has entries $a_{11},a_{12}$, the partial derivatives of $\dot u$ with respect to $u$ and $v$ at $E^*$, and $a_{21},a_{22}$, the partial derivatives of $\dot v$ with respect to $u$ and $v$ at $E^*$. Its trace is $a_{11}+a_{22}$, and its determinant is $a_{11}a_{22}-a_{12}a_{21}$. Both depend on $m$.

**Theorem.** When $E^*$ is feasible, a simple Hopf bifurcation occurs at the unique $m=m_H$ where the trace of the Jacobian at $E^*$ vanishes, provided its determinant is positive there.

## Proof sketch

The characteristic polynomial of the Jacobian at $E^*$ is $\lambda^2-(a_{11}+a_{22})\lambda+(a_{11}a_{22}-a_{12}a_{21})$. At a simple root $m_H$ of the trace with a positive determinant there, the eigenvalues are a purely imaginary pair. Transversal crossing of the imaginary axis then gives the bifurcation.

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2, Theorem 2.2, <https://doi.org/10.48550/arXiv.2411.10551>.
