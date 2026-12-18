# The Dirichlet heat semigroup on an ordered interval chamber has a strictly positive determinant kernel

Fix $L,\kappa>0$, an integer $m\ge1$, and the chamber $C=\{0<x_1<\cdots<x_m<L\}$. Let $e_j(x)=\sqrt{2/L}\sin(j\pi x/L)$ and

$$
 K_t(x,y)=\sum_{j\ge1}e^{-\kappa t(j\pi/L)^2}e_j(x)e_j(y),\qquad D_t(x,y)=\det[K_t(x_i,y_j)]_{i,j=1}^m.
$$

For $t>0$, $D_t$ is the Dirichlet heat kernel on $C$ for the equation $u_t=\kappa\Delta u$, with ordinary $m$-dimensional Lebesgue measure. It vanishes when either argument reaches the chamber boundary. For all interior $x,y$ and $t,s>0$,

$$
 D_{t+s}(x,y)=\int_C D_t(x,z)D_s(z,y)\,dz,\qquad D_t(x,y)>0.
$$

Thus every ordered minor of the one-dimensional interval kernel is strictly positive, with no requirement that its two ordered lists of points coincide.

## Depends on

- [Heat Solution semigroup of exp growth](heat-solution-semigroup-of-exp-growth.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Weak maximum principle for the heat equation](../heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.6)–(6.1.9), printed p. 210, for the one-particle Dirichlet sine modes and coefficients. The main result is derived here.
