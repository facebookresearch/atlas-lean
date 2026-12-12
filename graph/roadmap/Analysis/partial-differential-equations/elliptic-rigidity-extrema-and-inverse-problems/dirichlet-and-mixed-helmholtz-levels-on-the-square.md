# Dirichlet and mixed Helmholtz levels on the square

On the square $0<x,y<\pi$ consider $\Delta u+\lambda u=0$. With $u=0$ on all four sides and $\lambda=5$, the classical solutions are exactly

$$u(x,y)=a\sin x\sin(2y)+b\sin(2x)\sin y,$$

where $a,b$ are arbitrary constants. With $u=0$ on $x=0$ and $y=0$, but $u_x=0$ on $x=\pi$ and $u_y=0$ on $y=\pi$, the only classical solution is zero at **each** of $\lambda=5$ and $\lambda=2$. Here the differential equation and the indicated traces are understood classically; the Fourier computation applies directly to solutions twice continuously differentiable up to the sides.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in Cartesian coordinates on this square $\Delta u=u_{xx}+u_{yy}$.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the side conditions prescribe either the value or the indicated first derivative, not both on one side.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescaling gives completeness of $\sin(nx)$, $n\ge1$, on $(0,\pi)$. For the mixed sides use $\sin((m+1/2)x)$, $m\ge0$. These vanish at zero and have derivative zero at $\pi$. If $h$ is orthogonal to them, reflect it evenly about $\pi$ onto $(0,2\pi)$. Its full sine coefficients there against $\sin(nx/2)$ vanish: for odd $n$ they are twice the original zero coefficients, and for even $n$ the two halves cancel. Hence the extension and $h$ vanish in $L^2$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): use the same complete one-dimensional sine system in both coordinates. If all product coefficients of a square-integrable function vanish, each partial coefficient in $x$ has every $y$-coefficient zero. By Cauchy–Schwarz on the finite interval these partial coefficients are in $L^2$. Intersecting the countably many full-measure sets and using completeness in $x$ proves completeness on the square.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate twice by parts in each variable against a product mode $v$. The endpoint term $u_xv-uv_x$ vanishes wherever $u=v=0$ or $u_x=v_x=0$, and likewise in $y$. Thus each coefficient satisfies $(\lambda-k^2-l^2)\int uv=0$. For positive integers $k,l$, $k^2+l^2=5$ occurs only for $(1,2),(2,1)$, and both products solve the original problem. For $k=m+1/2$, $l=n+1/2$, the equality requires $4\lambda=(2m+1)^2+(2n+1)^2\equiv2\pmod 8$, impossible for $4\lambda=20$ or $8$. Completeness excludes any other component; continuity turns the almost-everywhere equalities into pointwise ones.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=175), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The three classifications are posed as an exercise in the problems to §§4.3–4.5, Problems 8, 11 and 12, printed p. 165. The mixed one-dimensional modes are §4.2, Example 4.2.3, (4.2.9)–(4.2.12), pp. 132–133.
