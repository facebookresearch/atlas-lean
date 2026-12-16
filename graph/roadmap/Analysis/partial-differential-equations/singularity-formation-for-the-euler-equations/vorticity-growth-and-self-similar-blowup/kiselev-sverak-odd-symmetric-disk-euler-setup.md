# Odd-symmetric disk Euler setup

Use coordinates in which the lowest point of the disk is the origin, its center is $e_2=(0,1)$, and

$$
D=\{x\in\mathbb R^2:|x-e_2|\le 1\},\qquad
D^+=D\cap\{x_1\ge 0\}.
$$

Write $D^\circ$ for the [interior](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md) of $D$. Initial vorticity data in this setup are functions $\omega_0\in C^\infty(D)$, smooth up to the [boundary](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md), satisfying

$$
\omega_0(-x_1,x_2)=-\omega_0(x_1,x_2),\qquad
\omega_0(x_1,x_2)\ge 0\quad\text{when }x_1>0.
$$

A *global smooth solution* of the two-dimensional incompressible Euler equations on $D$ with initial vorticity $\omega_0$ and impermeable (no-flow) boundary condition consists of smooth velocity and pressure fields $u = (u_1, u_2) \in C^\infty(D \times [0, \infty); \mathbb R^2)$ and $p \in C^\infty(D \times [0, \infty); \mathbb R)$ satisfying $\partial_t u + (u \cdot \nabla) u + \nabla p = 0$ and $\nabla \cdot u = 0$ on $D \times [0, \infty)$, the boundary condition $u(x, t) \cdot n(x) = 0$ for $x \in \partial D$ (where $n(x)$ is the unit outer normal to $\partial D$), and initial scalar two-dimensional vorticity $\omega(x, t) := \partial_{x_2} u_1(x, t) - \partial_{x_1} u_2(x, t)$ with $\omega(x, 0) = \omega_0(x)$.

## Depends on

- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Proof depends on

None.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 1 (no-flow boundary condition) and Section 3, opening setup, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
