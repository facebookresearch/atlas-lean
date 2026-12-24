# Odd-symmetric disk Euler setup

Use coordinates in which the disk's bottom point is the origin, its center is $e_2=(0,1)$, and

$$
D=\{x\in\mathbb R^2:|x-e_2|\le 1\},\qquad
D^+=D\cap\{x_1\ge 0\}.
$$

Write $D^\circ$ for the [interior](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md) of $D$. Initial vorticity data in this setup are functions $\omega_0\in C^\infty(D)$, smooth up to the [boundary](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md) (in [$C^k(D)$](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md) for every $k$), satisfying

$$
\omega_0(-x_1,x_2)=-\omega_0(x_1,x_2),\qquad
\omega_0(x_1,x_2)\ge 0\quad\text{when }x_1>0.
$$

A *global smooth solution* of the two-dimensional incompressible Euler equations on $D$ with initial vorticity $\omega_0$ and the no-flow boundary condition is a function $\omega\in C^\infty(D\times[0,\infty))$ with $\omega(\cdot,0)=\omega_0$ and $\partial_t\omega+(u\cdot\nabla)\omega=0$ on $D\times[0,\infty)$, where the velocity is $u(x,t)=\nabla^\perp\int_D G_D(x,y)\,\omega(y,t)\,dy$ with $\nabla^\perp=(\partial_{x_2},-\partial_{x_1})$ and $G_D$ the Green function of the Laplacian on $D$ with zero boundary values in the source's sign ($\psi=\int_D G_D(\cdot,y)f(y)\,dy$ solves $\Delta\psi=f$, $\psi|_{\partial D}=0$; the negative of the [Dirichlet Green's function](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)).

## Depends on

- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md)
- [Dirichlet Green's function from a harmonic correction](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)

## Proof depends on

None.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 1, equation (1.1) and the velocity convention, p. 1205; Section 2, (2.9), p. 1209; Section 3, opening setup, pp. 1210–1211, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- Read in the published version (*Annals of Mathematics* 180 (2014), 1205–1220, the journal's PDF); locators are its printed pages.
