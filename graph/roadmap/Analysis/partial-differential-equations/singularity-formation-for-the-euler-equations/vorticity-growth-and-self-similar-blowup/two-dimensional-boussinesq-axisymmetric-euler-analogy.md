# Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy

The inviscid two-dimensional Boussinesq vorticity–density equations share the same vorticity-advection and scalar-forcing structure away from the symmetry axis as the three-dimensional axisymmetric incompressible Euler equations with swirl in variables $(r u^\theta, \omega^\theta/r)$.

1. **Inviscid two-dimensional Boussinesq system (Chen–Hou 2021, Section 2, Eqs. (2.1)–(2.3)):** On the upper half-plane $\mathbb{R}_+^2 = \{(x, y) : y \ge 0\}$ with no-flow boundary condition $\psi(x, 0) = 0$, the inviscid 2D Boussinesq equations for scalar vorticity $\omega$ and density $\theta$ are

$$
\partial_t \omega + (u \cdot \nabla) \omega = \partial_x \theta, \qquad \partial_t \theta + (u \cdot \nabla) \theta = 0, \qquad -\Delta \psi = \omega, \qquad u = (-\partial_y \psi, \partial_x \psi).
$$

2. **Three-dimensional axisymmetric Euler equations with swirl (Chen–Hou 2021, Section 9, Eqs. (9.2)–(9.4)):** In cylindrical coordinates $(r, \theta, z)$ on the cylinder $D = \{(r, z) : r \in [0, 1], \; z \in \mathbb{T}\}$ with azimuthal velocity $u^\theta$, azimuthal vorticity $\omega^\theta$, and stream function $\tilde{\psi}$ obeying $\tilde{\psi}(1, z) = 0$, the axisymmetric Euler system reads

$$
\partial_t (r u^\theta) + u^r \partial_r (r u^\theta) + u^z \partial_z (r u^\theta) = 0, \qquad \partial_t \left( \frac{\omega^\theta}{r} \right) + u^r \partial_r \left( \frac{\omega^\theta}{r} \right) + u^z \partial_z \left( \frac{\omega^\theta}{r} \right) = \frac{1}{r^4} \partial_z \left( (r u^\theta)^2 \right),
$$

with Biot–Savart law $-(\partial_{rr} + \frac{1}{r}\partial_r + \partial_{zz})\tilde{\psi} + \frac{1}{r^2}\tilde{\psi} = \omega^\theta$, $u^r = -\partial_z \tilde{\psi}$, and $u^z = \partial_r \tilde{\psi} + \frac{1}{r}\tilde{\psi}$. Introducing $\tilde{\theta} := (r u^\theta)^2$ and $\tilde{\omega} := \omega^\theta / r$ makes $\tilde{\theta}$ an advected scalar forcing $\tilde{\omega}$ through $\partial_z \tilde{\theta}$, matching the vorticity–density coupling of the 2D Boussinesq system away from $r = 0$.

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

None.

## Sources

- J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with $C^{1,\alpha}$ velocity and boundary*, Commun. Math. Phys. 383(3) (2021), 1559–1667, Section 2 (Eqs. (2.1)–(2.3)) and Section 9 (Eqs. (9.2)–(9.4)), [DOI:10.1007/s00220-021-04067-1](https://doi.org/10.1007/s00220-021-04067-1) (author copy: [arXiv:1910.00173v4](https://arxiv.org/abs/1910.00173v4)).
- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, Section 1.2, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0).
