# Primitives from triangle integrals on a star-like set

Let $U\subseteq\mathbb C$ be open and star-like about $z_0\in U$: for every $z\in U$ the entire segment $[z_0,z]$ lies in $U$. Let $g:U\to\mathbb C$ be continuous. Suppose that

$$
\int_{\partial T} g(\zeta)\,d\zeta=0
$$

for every closed filled triangle $T\subseteq U$ with three noncollinear vertices. Its boundary is traversed once counterclockwise along the three edges.

Then the function

$$
G(z)=\int_{[z_0,z]}g(\zeta)\,d\zeta
$$

is a primitive of $g$ on $U$: it is holomorphic with $G'(z)=g(z)$ for every $z\in U$. The segment is directed from $z_0$ to $z$, with integral zero at $z=z_0$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Star-like plane domain](../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-star-like.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Complex integral along a piecewise smooth path](integral-on-a-piecewise-smooth-plane-path.md)
- [Primitive on a plane region](primitive-on-a-plane-region.md)

## Proof depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Straight segments are piecewise continuously differentiable](../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-segment.md)
- [ML estimate for contour integrals](norm-contour-integral-le.md)

## Expansion

Separate the cancellation of oriented segment integrals, including the collinear case, from the short-segment estimate in the difference quotient. The triangle used in the proof has vertices $z_0,z,z+h$.

## Sources

- J. Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=67), v1.10 (2026), §3.1, Definition 3.1.3 and the note on zero velocity, p. 53; §3.2, Definition 3.2.8 and the boundary convention, pp. 62–63; Definition 3.2.10 and Proposition 3.2.11 with its segment construction, pp. 66–67.
