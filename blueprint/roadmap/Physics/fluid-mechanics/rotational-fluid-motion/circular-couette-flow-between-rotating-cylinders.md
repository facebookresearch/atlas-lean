# Circular Couette flow between rotating cylinders

A viscous incompressible fluid between coaxial cylinders of radii $a < b$ turning at angular velocities $\omega_a$, $\omega_b$ has the steady rotating solution $\omega(r) = -A/(2r^2) + B$, and transmits a torque independent of radius.

Let $0 < a < b$, $\omega_a, \omega_b \in \mathbb R$, viscosity $\eta > 0$ and density $\rho > 0$, and put

$$A = \frac{2a^2b^2}{b^2 - a^2}(\omega_b - \omega_a), \qquad B = \frac{b^2\omega_b - a^2\omega_a}{b^2 - a^2}, \qquad \omega(r) = -\frac{A}{2r^2} + B .$$

In the annulus $D = \{(x, y, z) : a < r < b\}$, $r = \sqrt{x^2 + y^2}$, let $v = \omega(r)(-y, x, 0)$ and let $p$ be any function of $r$ with $p'(r) = \rho\, r\,\omega(r)^2$. Then $(v, p)$ is a smooth steady solution of the incompressible Navier–Stokes equations without body force,

$$\rho(v\cdot\nabla)v = -\nabla p + \eta\nabla^2 v, \qquad \nabla\cdot v = 0,$$

satisfying the no-slip conditions $\omega(a) = \omega_a$, $\omega(b) = \omega_b$. Among velocity fields of the form $\omega(r)(-y, x, 0)$ with $\omega \in C^2([a, b])$, it is the only steady solution with these boundary values. The torque that the fluid outside radius $r$ exerts on the fluid inside, per length $l$ along the axis, is

$$\tau = 2\pi\eta\, l\, r^3\omega'(r) = \frac{4\pi\eta\, l\, a^2 b^2}{b^2 - a^2}(\omega_b - \omega_a),$$

the same for every $r \in [a, b]$. Rigid rotation, $\omega_a = \omega_b$, transmits no torque.

The solution describes the observed flow only below a critical rotation rate of the inner cylinder; above it the flow breaks into Taylor vortex bands.

## Depends on

None.

## Proof depends on

None.

## Expansion

The azimuthal velocity $v_\varphi = r\omega = Br - A/(2r)$ is a combination of $r$ and $1/r$, both annihilated by $v_\varphi'' + v_\varphi'/r - v_\varphi/r^2$, the azimuthal part of the vector Laplacian, so the viscous term vanishes. The convective acceleration is $-(v_\varphi^2/r)\,e_r$, balanced by the radial pressure gradient. The shear stress on a cylinder of radius $r$ is $\eta r\omega'(r)$, so the torque is $2\pi r^2 l\cdot\eta r\omega'(r)$; constancy of the torque in a steady state makes $r^3\omega'$ constant, whose solutions are $-A/(2r^2) + B$, with $A$, $B$ fixed by the boundary values.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 41-1, Eqs. (41.1)–(41.11), and Section 41-6; free online edition, California Institute of Technology, [Chapter 41](https://www.feynmanlectures.caltech.edu/II_41.html).
