# Bounded John domain

For $n\ge1$, a bounded open set $\Omega\subset\mathbb R^n$ is a John domain in the following sense if there exist a center $x_0\in\Omega$ and a constant $c_J\ge1$ with this property: for every $x\in\Omega$ there is a continuous path $\gamma:[0,1]\to\Omega$, from $x$ to $x_0$, such that

$$
\operatorname{dist}(\gamma(t),\partial\Omega)\ \ge\ c_J^{-1}|\gamma(t)-x|\qquad(0\le t\le1).
$$

The left side is the infimum of the Euclidean distances to the boundary. The right side uses displacement from the starting point, not length traveled along the path.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md): the distance and displacement are Euclidean.
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): a continuous path connects each starting point to the same center.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the distance in the path condition is to the topological boundary of the domain.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.4, “Sobolev inequalities on domains”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=144), Department of Mathematics, Aalto University, 2026, Definition 5.31, printed p. 141.

## Related topics

- [John domains with center at infinity](../../../../Dynamics/complex-dynamics/polynomial-julia-sets-and-basins-of-infinity/is-john-domain-at-infinity.md): the planar exterior version joins points to infinity; it is not the bounded-domain definition.
