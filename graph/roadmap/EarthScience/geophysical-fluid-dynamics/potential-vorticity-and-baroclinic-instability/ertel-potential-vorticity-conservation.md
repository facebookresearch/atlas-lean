# Ertel's potential vorticity theorem

In an inviscid rotating compressible fluid under conservative body forces, the scalar product of absolute vorticity with the gradient of a materially conserved thermodynamic scalar, divided by density, is conserved following fluid parcels whenever density depends only on pressure and that scalar.

Let $U \subseteq \mathbb{R}^3$ and $J \subseteq \mathbb{R}$ be open, and let $\boldsymbol{\Omega} \in \mathbb{R}^3$ be a constant planetary rotation vector. Let velocity $\mathbf{u} \in C^2(U \times J; \mathbb{R}^3)$, positive density $\rho \in C^2(U \times J; (0, \infty))$, pressure $p \in C^2(U \times J)$, conservative geopotential $\Phi \in C^2(U \times J)$, and scalar tracer $\lambda \in C^2(U \times J)$ satisfy the inviscid rotating Euler momentum and mass-continuity equations

$$
\frac{D\mathbf{u}}{Dt} + 2\boldsymbol{\Omega} \times \mathbf{u} = -\frac{1}{\rho}\nabla p - \nabla\Phi, \qquad \frac{D\rho}{Dt} + \rho(\nabla \cdot \mathbf{u}) = 0,
$$

where $D/Dt = \partial_t + \mathbf{u} \cdot \nabla$. Define the absolute vorticity $\boldsymbol{\omega}_a$ and **Ertel potential vorticity** $Q$ by

$$
\boldsymbol{\omega}_a = \nabla \times \mathbf{u} + 2\boldsymbol{\Omega}, \qquad Q = \frac{\boldsymbol{\omega}_a \cdot \nabla\lambda}{\rho}.
$$

Assume that $\lambda$ is materially conserved ($D\lambda/Dt = 0$ on $U \times J$) and that the baroclinic-solenoidal triple product vanishes: $(\nabla\rho \times \nabla p) \cdot \nabla\lambda = 0$ on $U \times J$ (which holds automatically when $\rho = \rho(p, \lambda)$, such as for potential temperature $\theta$ or specific entropy in a dry ideal gas). Then on $U \times J$,

$$
\frac{DQ}{Dt} = 0.
$$

This theorem generalizes [shallow-water potential vorticity conservation](../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md) and the nonrotating [ideal vorticity equation](../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md) to three-dimensional stratified rotating flows.

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)
- [Shallow-water potential vorticity is conserved along a trajectory](../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md)

## Proof depends on

- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)

## Sources

- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 4.5, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- P. Muller, *Ertel's potential vorticity theorem in physical oceanography*, Rev. Geophys. 33(1) (1995), 67–97, Section 2, [DOI:10.1029/94RG03215](https://doi.org/10.1029/94RG03215).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 2.5, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
