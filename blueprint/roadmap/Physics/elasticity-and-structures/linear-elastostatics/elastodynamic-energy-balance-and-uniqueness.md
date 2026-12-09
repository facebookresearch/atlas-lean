# Neumann energy balance and uniqueness for linear isotropic elastodynamics

For a bounded isotropic elastic solid with positive-definite strain energy ($\mu > 0$, $3\lambda+2\mu > 0$), the total kinetic plus elastic energy evolves by the work rate of body forces and boundary tractions, implying uniqueness of smooth initial-boundary-value solutions.

**Theorem (Neumann).** Let $\Omega \subset \mathbb{R}^3$ be a bounded open domain with piecewise-$C^1$ boundary $\partial\Omega = \Gamma_u \cup \Gamma_t$ (disjoint measurable pieces) and outward unit normal $\mathbf{n}$, let $T > 0$, and let $\rho > 0$, $\mu > 0$, and $3\lambda + 2\mu > 0$. For a $C^2$ displacement field $\mathbf{u}$ on $\overline{\Omega} \times [0, T]$, define the quadratic isotropic strain-energy density and total mechanical energy

$$
W(\boldsymbol{\varepsilon}) = \frac{\lambda}{2}(\operatorname{tr}\boldsymbol{\varepsilon})^2 + \mu\,\boldsymbol{\varepsilon}:\boldsymbol{\varepsilon}, \qquad \mathcal{E}(t) = \int_\Omega \left(\frac{1}{2}\rho\left|\frac{\partial\mathbf{u}}{\partial t}\right|^2 + W\big(\boldsymbol{\varepsilon}(\mathbf{u})\big)\right)d^3 x.
$$

**1. Elastodynamic power balance.** Every $C^2$ solution of $\rho\ddot{\mathbf{u}} = \nabla\cdot\boldsymbol{\sigma} + \mathbf{f}$ satisfies, for all $t \in [0, T]$,

$$
\frac{d\mathcal{E}}{dt} = \int_\Omega \mathbf{f}\cdot\frac{\partial\mathbf{u}}{\partial t}\,d^3 x + \iint_{\partial\Omega} (\boldsymbol{\sigma}\mathbf{n})\cdot\frac{\partial\mathbf{u}}{\partial t}\,dS.
$$

**2. Uniqueness of initial-boundary-value solutions.** At most one $C^2$ solution $\mathbf{u}$ on $\overline{\Omega}\times[0, T]$ satisfies the Navier–Cauchy equation together with prescribed initial data $\mathbf{u}(\cdot, 0) = \mathbf{u}_0$, $\partial_t\mathbf{u}(\cdot, 0) = \mathbf{v}_0$ on $\Omega$ and mixed boundary data $\mathbf{u} = \bar{\mathbf{u}}$ on $\Gamma_u\times[0, T]$, $\boldsymbol{\sigma}\mathbf{n} = \bar{\mathbf{t}}$ on $\Gamma_t\times[0, T]$.

## Context

Classical elastodynamic counterpart of uniqueness in linear elastostatics, resting directly on positive definiteness of the isotropic elastic strain energy.

## Depends on

- [Navier–Cauchy equation of linear isotropic elastodynamics](navier-cauchy-equation-of-isotropic-elastodynamics.md)
- [The isotropic elastic energy of a nonzero small strain is positive](../isotropic-elastic-energy/elastic-energy-pos.md)

## Proof depends on

- [Navier–Cauchy equation of linear isotropic elastodynamics](navier-cauchy-equation-of-isotropic-elastodynamics.md)
- [The isotropic elastic energy of a nonzero small strain is positive](../isotropic-elastic-energy/elastic-energy-pos.md)

## Expansion

Dot the momentum equation with $\partial_t\mathbf{u}$, integrate over $\Omega$, and apply the divergence theorem and stress symmetry to identify $\boldsymbol{\sigma}:\dot{\boldsymbol{\varepsilon}} = \partial_t W$. For uniqueness, the difference $\mathbf{w} = \mathbf{u}_1 - \mathbf{u}_2$ solves the homogeneous problem with zero initial and boundary work, so $\mathcal{E}(\mathbf{w}; t) = \mathcal{E}(\mathbf{w}; 0) = 0$ for all $t \in [0, T]$; positive definiteness of $\frac{1}{2}\rho|\partial_t\mathbf{w}|^2$ and $W(\boldsymbol{\varepsilon})$ forces $\partial_t\mathbf{w} \equiv \mathbf{0}$, hence $\mathbf{w} \equiv \mathbf{0}$ from $\mathbf{w}(\cdot, 0) = \mathbf{0}$.

## Sources

- M. E. Gurtin, *The Linear Theory of Elasticity*, in *Handbuch der Physik* Vol. VIa/2 (Springer, 1972), Section 63, [doi.org](https://doi.org/10.1007/978-3-662-39776-3_1).
- J. D. Achenbach, *Wave Propagation in Elastic Solids* (North-Holland, 1973), Section 2.10, [ScienceDirect](https://doi.org/10.1016/B978-0-7204-0325-1.X5001-2).
