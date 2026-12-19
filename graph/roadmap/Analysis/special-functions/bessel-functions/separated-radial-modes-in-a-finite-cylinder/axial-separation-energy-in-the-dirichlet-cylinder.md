# Axial separation energy in the Dirichlet cylinder

In the solid cylinder $0\le r<a$, $0<z<b$, with $a,b>0$, write $(x,y)=(r\cos\theta,r\sin\theta)$ in each horizontal disk, with $\theta$ taken modulo $2\pi$ and the polar differential formula used only at $r>0$. Fix $\omega\in\mathbb R$. Let a nonzero real product, twice continuously differentiable in interior Cartesian coordinates and continuous up to the boundary, $u=Z(z)v(r,\theta)$ solve $-\Delta u=\omega^2u$ with zero Dirichlet data on both caps and on the side. The axial factor solves $-Z''=\beta Z$ and vanishes at $0,b$. For some integer $m\ge1$, $\beta=(\pi m/b)^2$ and $Z$ is a scalar multiple of $\sin(\pi m z/b)$. The transverse disk factor satisfies $-\Delta_{r,\theta}v=\lambda v$, $v(a,\theta)=0$, with $\lambda=\omega^2-\beta$. Here $\Delta_{r,\theta}$ is the planar Laplacian in the disk.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): in horizontal variables and height the Cartesian Laplacian of the product is $Z\Delta_{x,y}v+vZ''$. Fix a disk point with $v\ne0$ to obtain the axial ODE, and then a height with $Z\ne0$ to obtain the disk equation. The zero cap and side traces give the respective Dirichlet conditions without division at zeros.
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): rescale the axial interval to $(0,\pi)$ to identify the positive squared frequencies.
- [Dirichlet eigenvalues of the Laplacian on the unit interval](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md): rescale the unit-interval sine mode to length $b$; the overall nonzero constant is not fixed by the cap conditions.
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): for fixed positive axial frequency the pair $(Z,Z')$ solves a homogeneous constant-matrix system. At $z=0$ match its value and derivative by a scalar multiple of the sine mode; uniqueness then gives the same factor on the entire axial interval.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=285), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.2, (8.2.7)–(8.2.9) and the separation immediately below them, p. 275; the one-dimensional Dirichlet factor is Proposition 4.1.1, (4.1.9)–(4.1.10), p. 129.
