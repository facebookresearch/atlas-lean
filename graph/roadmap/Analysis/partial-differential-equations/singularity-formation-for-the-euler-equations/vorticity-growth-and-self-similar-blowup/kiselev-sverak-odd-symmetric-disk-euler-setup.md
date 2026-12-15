# Odd-symmetric disk Euler setup

Use coordinates in which the lowest point of the disk is the origin, its center is $e_2=(0,1)$, and

$$
D=\{x\in\mathbb R^2:|x-e_2|\le 1\},\qquad
D^+=D\cap\{x_1\ge 0\}.
$$

Write $D^\circ$ for the [interior](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md) of $D$. Initial vorticity data in this setup are functions $\omega_0\in C^\infty(D)$, smooth up to the boundary, satisfying

$$
\omega_0(-x_1,x_2)=-\omega_0(x_1,x_2),\qquad
\omega_0(x_1,x_2)\ge 0\quad\text{when }x_1>0.
$$

Fix a global smooth solution of the two-dimensional incompressible Euler equations with these initial data and the impermeable / no-flow condition $u(x, t) \cdot n(x) = 0$ for $x \in \partial D$, where $n(x)$ is the unit outer normal vector to $\partial D$. Denote its velocity by $u=(u_1,u_2)$ and its vorticity by $\omega(x,t)$, where $t\ge 0$ and $\omega(x,0)=\omega_0(x)$.

## Depends on

- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)

## Proof depends on

None.

## Expansion

- Define scalar two-dimensional vorticity $\omega = \partial_{x_1} u_2 - \partial_{x_2} u_1$ of a planar velocity field (Kiselev and Šverák 2014, Section 1).
- Define global smooth solution of the two-dimensional incompressible Euler equations with impermeable boundary condition $u \cdot n = 0$ on $\partial D$ (Kiselev and Šverák 2014, Section 1 and Section 3).

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 1 (no-flow boundary condition) and Section 3, opening setup, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
