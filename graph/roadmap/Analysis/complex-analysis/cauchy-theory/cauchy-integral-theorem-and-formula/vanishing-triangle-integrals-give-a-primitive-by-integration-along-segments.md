# Vanishing triangle integrals give a primitive by integration along segments

Let $U\subseteq\mathbb C$ be open and star-shaped about $a\in U$: for every $z\in U$, the segment from $a$ to $z$ lies in $U$. Let $f:U\to\mathbb C$ be continuous. Suppose that for every closed, filled triangle $T\subset U$ with three noncollinear vertices, the integral of $f(\zeta)\,d\zeta$ along its counterclockwise boundary is zero.

Then a primitive of $f$ on all of $U$ is given by integrating along the straight segment oriented from $a$ to $z$:

$$F(z)=\int_{[a,z]} f(\zeta)\,d\zeta.$$

That is, $F$ is holomorphic on $U$ and $F'(z)=f(z)$ for every $z\in U$.

## Depends on

- [Closed segment in the plane](../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md): the star condition is that $a+t(z-a)$ belongs to $U$ for all $z\in U$ and $0\le t\le1$.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity of the given function.
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md): the filled triangle is the convex hull of its three vertices.
- [Primitive of a function on a plane region](../contour-integrals-and-antiderivatives/primitive-on-a-plane-region.md): $U$ is a region, since it is open and every point is joined to $a$ by a segment in $U$, so it is connected.
- [Complex derivative at a point](../cauchy-riemann-equations/complex-derivative.md): the oriented segment integral defining $F$ is $(z-a)\int_0^1 f(a+t(z-a))\,dt$.

## Proof depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): reversing an oriented edge negates the integral.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): on a common line, splitting an interval into adjacent pieces splits its integral: add the two restricted integrands, ignoring the single endpoint. This gives cancellation even when the three vertices are collinear.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): when $h$ is small, $[z,z+h]$ lies in a disc inside $U$. Joining every point of this edge to $a$ keeps the filled triangle in $U$. Its boundary identity leaves just the short edge in $F(z+h)-F(z)$. The error after dividing by $h\ne0$ is bounded by $\sup_{\zeta\in[z,z+h]}|f(\zeta)-f(z)|$, which tends to zero by continuity.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=67), v1.10 (November 5, 2026), §3.2, Definition 3.2.8 and the boundary convention (pp. 62–63), Definition 3.2.10 (p. 66), and Proposition 3.2.11 with its segment construction and proof (p. 67).
- Pinned Mathlib: [a continuous function with vanishing rectangle integrals on a disc has a primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/HasPrimitives.lean#L274-L279).
