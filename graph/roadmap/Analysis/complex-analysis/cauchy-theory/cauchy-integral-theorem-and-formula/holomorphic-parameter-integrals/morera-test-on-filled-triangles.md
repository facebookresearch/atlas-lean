# Morera’s test on filled triangles

Let $U\subseteq\mathbb C$ be open and $f:U\to\mathbb C$ continuous. For each nondegenerate filled triangle $T\subseteq U$, assume

$$
\int_{\partial T}f(z)\,dz=0.
$$

Here $T$ is the closed convex hull of three noncollinear points, and the integral is the sum over the three edges in counterclockwise order. An edge from $a$ to $b$ contributes $(b-a)\int_0^1 f(a+t(b-a))\,dt$. Then $f$ is holomorphic on $U$. Connectedness of $U$ is not required.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Convex hull of a finite planar point set](../../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Complex integral along a piecewise smooth path](../../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md)

## Proof depends on

- [Primitive of a function on a plane region](../../contour-integrals-and-antiderivatives/primitive-on-a-plane-region.md): only local primitives on open discs are needed.
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the integral of a constant along a segment.
- [ML estimate for contour integrals](../../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): the difference from the constant integrand on a short segment.
- [Holomorphic functions are infinitely differentiable](../holomorphic-is-infinitely-differentiable.md): the derivative of a holomorphic primitive is holomorphic on the disc.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.1, Definition 3.1.3, p. 53 (line integral); §3.2, Definition 3.2.8, pp. 62–63 (filled triangle and orientation), Proposition 3.2.11 and proof, p. 67 (local primitive); §3.3, Theorem 3.3.3, p. 74 (holomorphy of the derivative), [Theorem 3.3.5 and proof, p. 76](https://www.jirka.org/ca/ca.pdf#page=76) (triangle test).
