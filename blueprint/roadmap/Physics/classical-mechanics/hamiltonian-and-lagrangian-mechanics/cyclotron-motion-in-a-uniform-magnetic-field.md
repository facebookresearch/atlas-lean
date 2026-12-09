# Cyclotron motion in a uniform magnetic field

This page describes the trajectories of a nonrelativistic charged particle, governed by the charged-particle Lagrangian, in a static magnetic field that is the same at every point, with no electric potential.

Let $m > 0$ be the mass of the particle and $e \in \mathbb{R}$ its charge. Let $\phi \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ and $A \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ be of class $C^2$, and set $B = \nabla \times A$. The Lagrangian of a particle at position $x$ with velocity $v$ is

$$
L(x, v, t) = \tfrac12 m |v|^2 + e\, v \cdot A(x, t) - e\, \phi(x, t) .
$$

A solution is a $C^2$ path that satisfies the Euler–Lagrange equations $\frac{d}{dt} \frac{\partial L}{\partial v} = \frac{\partial L}{\partial x}$ along it. Positions have Cartesian coordinates $(x, y, z)$, and $\hat z$ is the unit vector along the $z$-axis. The transverse velocity is the component of the velocity in the $xy$-plane.

**Theorem.** For $e \ne 0$, a time-independent vector potential $A$ with uniform curl $B = B_0 \hat z$, $B_0 \neq 0$, and $\phi = 0$ (for instance $A = \tfrac12 B_0(-y, x, 0)$), every solution moves uniformly along $\hat z$ while its projection on the $xy$-plane runs around a circle (a point if the transverse velocity vanishes) at the angular frequency $|e B_0| / m$.

## Depends on

None.

## Proof depends on

- [Lorentz force from a charged-particle Lagrangian](lorentz-force-from-a-charged-particle-lagrangian.md)

## Expansion

The proof integrates the linear system $m \dot v = e B_0 (v_y, -v_x, 0)$. For the relativistic cyclotron frequency $|eB_0|/(\gamma m)$ and helix radius, see [helical motion in a uniform magnetic field](../../fields-electromagnetism/charged-particle-motion/helical-motion-in-a-uniform-magnetic-field.md).

## Sources

- D. Tong, *Classical Dynamics*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf), University of Cambridge, §4.1.3, Eqs. (4.27)–(4.33).
