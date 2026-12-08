# Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy

The inviscid two-dimensional Boussinesq equations are closely analogous away from the symmetry axis to the three-dimensional axisymmetric incompressible Euler equations with swirl, with squared swirl playing the role of active density.

1. **Inviscid two-dimensional Boussinesq system (vorticity–density form):** On a domain $\Omega \subset \mathbb{R}^2$ (with impermeable boundary $u \cdot \mathbf{n} = 0$ on $\partial\Omega$), the inviscid 2D Boussinesq system for scalar vorticity $\omega = \partial_1 u_2 - \partial_2 u_1$ and density/buoyancy $\theta$ (with vertical gravity pointing along $-e_2$) is

$$
\partial_t \omega + (u \cdot \nabla) \omega = \partial_1 \theta, \qquad \partial_t \theta + (u \cdot \nabla) \theta = 0, \qquad u = \nabla^\perp \psi = (\partial_2 \psi, -\partial_1 \psi), \qquad -\Delta \psi = \omega.
$$

2. **Three-dimensional axisymmetric Euler equations with swirl (cylindrical form):** In cylindrical coordinates $(r, \phi, z)$ with axisymmetric velocity $\mathbf{u} = u^r(r, z, t)\mathbf{e}_r + u^\phi(r, z, t)\mathbf{e}_\phi + u^z(r, z, t)\mathbf{e}_z$, azimuthal vorticity $\omega^\phi = \partial_z u^r - \partial_r u^z$, and azimuthal vector stream function $\psi^\phi(r, z, t)$ satisfying $u^r = -\partial_z \psi^\phi$ and $u^z = \frac{1}{r}\partial_r(r \psi^\phi)$, introducing the rescaled variables $u_1 := u^\phi / r$, $\omega_1 := \omega^\phi / r$, and $\psi_1 := \psi^\phi / r$ defines the **Hou–Luo axisymmetric variables** $(u_1, \omega_1, \psi_1)$ on the $(r, z)$ half-plane.

## Remarks

Writing the axisymmetric Euler vorticity and swirl equations in $(u_1, \omega_1, \psi_1)$ yields $\partial_t \omega_1 + u^r \partial_r \omega_1 + u^z \partial_z \omega_1 = \partial_z(u_1^2)$, $\partial_t u_1 + u^r \partial_r u_1 + u^z \partial_z u_1 = 2 u_1 \partial_z \psi_1$, and $-(\partial_r^2 + \frac{3}{r}\partial_r + \partial_z^2)\psi_1 = \omega_1$ (equivalently $\frac{D}{Dt}(\omega^\phi/r) = \frac{1}{r^4}\partial_z((r u^\phi)^2)$ with conserved circulation $r u^\phi$). Away from the axis $r = 0$ (for example near a cylindrical boundary $r = 1$), the variable $(r u^\phi)^2$ plays the role of $\theta$ and $(r, z)$ maps to $(x_2, x_1)$ of the 2D Boussinesq equations (Majda and Bertozzi 2002, Section 2.3; Chen and Hou 2021, Section 1).

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

None.

## Sources

- A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press (2002), Chapter 2, Section 2.3, [DOI:10.1017/cbo9780511613203](https://doi.org/10.1017/cbo9780511613203).
- J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with $C^{1,\alpha}$ velocity and boundary*, Commun. Math. Phys. 383(3) (2021), 1559–1667, Section 1, [DOI:10.1007/s00220-021-04067-1](https://doi.org/10.1007/s00220-021-04067-1).
