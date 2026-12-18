# A primitive constructed from integrals over polygonal paths

Let $G\subseteq\mathbb C$ be open and connected, fix $z_0\in G$, and let $f:G\to\mathbb C$ be continuous. Suppose $\int_\lambda f(w)\,dw=0$ whenever $\lambda$ is a closed polygonal path in $G$, that is, a finite chain of directed line segments ending where it started. Then integrating from $z_0$ defines a primitive of $f$ on $G$: for each $z\in G$,

$$
F(z)=\int_\eta f(w)\,dw
$$

has the same value for every polygonal path $\eta$ in $G$ from $z_0$ to $z$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Polygonal Line](../../../../GraphTheory/planar-graphs-and-minors/graph-drawing-and-crossing-numbers/crossing-numbers-of-graphs/polygonal-drawing/polygonal-line.md): the ordered chain of straight segments, identifying the complex plane with the real plane.
- [Complex integral along a piecewise smooth path](integral-on-a-piecewise-smooth-plane-path.md)
- [Primitive of a function on a plane region](primitive-on-a-plane-region.md)

## Proof depends on

- [Fundamental theorem of contour integration](contour-integral-of-has-deriv-at.md): the endpoint formula for integrating the constant function $1$.
- [ML estimate for contour integrals](norm-contour-integral-le.md): the estimate on the short segment from $z$ to $z+h$.

## Expansion

For linearity, reversal and concatenation, use Romik, §5, Proposition 1(a)–(b), p. 15. For segment chains, Lebl, §3.1.4, Definition 3.1.12 and Exercise 3.1.14, p. 60, treats arbitrary directions; the horizontal-and-vertical chain existence theorem for a plane region still needs a source.

## Related topics

- [A primitive constructed from vanishing closed-path integrals](primitive-from-vanishing-closed-path-integrals.md)
- [Cauchy–Goursat theorem for rectangles](../contour-integrals-over-rectangles/boundary-integral-eq-zero.md): vanishing on the boundary of a rectangle under a differentiability hypothesis.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.2, Corollary 4.2.10 and Theorem 4.2.9, pp. 66–67, equation (4.2); §1.4, Theorem 1.4.16, p. 15; §4.1, Proposition 4.1.8, including (a)–(c), pp. 63–64.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1.4, Definition 3.1.12 and Exercise 3.1.14, p. 60 (polygonal chains and same-endpoint approximation of a path integral by polygonal integrals; no restriction to horizontal and vertical segments).
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, §5, Proposition 1(a)–(c), p. 15 (integral rules), and Proposition 2 and its proof, p. 16 (the base-point construction and short-segment estimate under vanishing on all closed contours).
