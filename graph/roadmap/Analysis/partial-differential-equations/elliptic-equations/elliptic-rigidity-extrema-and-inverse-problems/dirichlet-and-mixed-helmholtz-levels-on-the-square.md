# Dirichlet and mixed Helmholtz levels on the square

On the square $0<x,y<\pi$ consider $\Delta u+\lambda u=0$, where $\Delta u=u_{xx}+u_{yy}$. With $u=0$ on all four sides and $\lambda=5$, the classical solutions are exactly

$$u(x,y)=a\sin x\sin(2y)+b\sin(2x)\sin y,$$

where $a,b$ are arbitrary constants. With $u=0$ on $x=0$ and $y=0$, but $u_x=0$ on $x=\pi$ and $u_y=0$ on $y=\pi$, the only classical solution is zero at **each** of $\lambda=5$ and $\lambda=2$. Here a classical solution is a function that is twice continuously differentiable on the open square and whose values and first partial derivatives extend continuously to the closed square; the equation holds on the open square, and the side conditions hold for these extensions.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- a page for the completeness in $L^2(0,\pi)$ of the half-integer sines $\sin((m+\tfrac12)x)$, $m\ge0$;
- a page showing that a continuous function on the closed square orthogonal to every product $\varphi_k(x)\psi_l(y)$ of two complete families of continuous functions on $[0,\pi]$ is zero;
- a page for Green's second identity on the square for a function that is $C^2$ inside with value and first partials extending continuously to the closed square and with $\Delta u$ integrable (automatic here since $\Delta u=-\lambda u$), tested against a smooth function;
- a page for the fact that every odd square is $1$ modulo $8$;
- [Green's second identity](../../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md), the smooth-boundary form of the identity above;
- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md), for the completeness of the integer sines.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=175), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Sections 4.3–4.5, Problems 8, 11 and 12, printed p. 165, for the setting: the equations $\Delta u+5u=0$ and $\Delta u+2u=0$ on the square $0<x,y<\pi$ with the Dirichlet and the mixed side conditions. The main result is derived here.
