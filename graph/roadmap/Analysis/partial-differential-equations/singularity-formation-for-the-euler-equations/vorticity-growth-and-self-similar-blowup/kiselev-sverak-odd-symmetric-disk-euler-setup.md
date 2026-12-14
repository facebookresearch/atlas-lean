# Odd-symmetric disk Euler setup

**Definition.** Use coordinates in which the lowest point of the disk is the origin, its center is $e_2=(0,1)$, and

$$
D=\{x\in\mathbb R^2:|x-e_2|\le 1\},\qquad
D^+=D\cap\{x_1\ge 0\}.
$$

Write $D^\circ$ for the interior of $D$. Initial vorticity data in this setup are functions $\omega_0\in C^\infty(D)$, smooth up to the boundary, satisfying

$$
\omega_0(-x_1,x_2)=-\omega_0(x_1,x_2),\qquad
\omega_0(x_1,x_2)\ge 0\quad\text{when }x_1>0.
$$

Fix a global smooth solution of the two-dimensional incompressible Euler equations with these initial data and the impermeable / no-flow condition $u(x, t) \cdot n(x) = 0$ for $x \in \partial D$, where $n(x)$ is the unit outer normal vector to $\partial D$. Denote its velocity by $u=(u_1,u_2)$ and its vorticity by $\omega(x,t)$, where $t\ge 0$ and $\omega(x,0)=\omega_0(x)$. The odd-symmetric class requires $\omega(-x_1,x_2,t)=-\omega(x_1,x_2,t)$ at every time.

## Depends on

- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

None; this is a definition.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 1 (no-flow boundary condition) and Section 3, opening setup, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
