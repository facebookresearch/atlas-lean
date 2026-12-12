# A negative Levi direction forces holomorphic extension across a boundary point

Suppose $U\subseteq\mathbb C^n$ is open with smooth boundary and the Levi form at $p\in\partial U$, for the sign of a defining function negative on $U$, has a negative eigenvalue. There is a neighborhood $W$ of $p$, chosen independently of $f$, such that every holomorphic $f:U\to\mathbb C$ agrees on $W\cap U$ with a holomorphic function on $W$. Thus, if $U$ is a domain, the same pair of open sets $W\cap U,W$ gives a common extension across the boundary, which rules out a domain of holomorphy. No continuous boundary values of $f$ are assumed.

## Depends on

- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Complex Hessian](../complex-hessian.md): the sign condition is on the restriction to the holomorphic tangent space, not on the ambient Hessian.
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Proof depends on

- [Quadratic normal form of a smooth real hypersurface](quadratic-boundary-normal-form.md): choose the negative square as the first tangential direction. On the disc through $p$ in this direction, its negative quadratic term dominates the cubic remainder off the center; small translates in the positive imaginary normal direction lie inside the domain.
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): after filling the Hartogs figure, agreement with the original function propagates from a nonempty open piece to the connected local interior overlap. The figure and a sufficiently small boundary neighborhood are chosen from $U,p$, before choosing $f$.

## Expansion

Attach the extension from the specific Hartogs figure contained in the negative Levi model to its filled polydisc, using Theorem 2.1.4 as in the proof on pp. 75–76.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, Theorem 2.3.11 (tomato can principle), pp. 75–76 and Figure 2.9, p. 77, which states that every holomorphic function on $U$ extends to a neighborhood of $p$, through the hull of a Hartogs figure $H\subset U$ fixed in the proof; §2.1, Theorem 2.1.4, pp. 49–50. The choice of $W$ independent of $f$ (from the fixed $H$) and agreement on all of $W\cap U$ rather than on $H$ are derived here.
