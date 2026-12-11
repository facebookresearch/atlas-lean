# Smooth CR data extend into a bounded strongly convex domain

Let $D\subseteq\mathbb C^n$ be a bounded strongly convex domain with smooth boundary and $n\ge2$. For every smooth CR function $f:\partial D\to\mathbb C$ there is $F\in C(\overline D)$ holomorphic on $D$ with $F|_{\partial D}=f$. Strong convexity here means positive real boundary Hessian on the nonzero real tangent vectors for the interior-negative sign. The conclusion is continuity up to the boundary, not holomorphy across the boundary.

## Depends on

- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Real Hessian](../../complex-hessian/real-hessian.md)
- [Bar Deriv Along](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): for hypersurface data on $M=\partial D$ use the tangential differential: $d_Mf(X)+i\,d_Mf(iX)=0$ whenever both real vectors $X,iX$ are tangent. The linked ambient formula describes these directions in local coordinates; no extension of $f$ is assumed.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [One-sided Lewy extension of smooth CR data](one-sided-extension-by-levi-sign.md): strong convexity gives a positive definite Levi form on the complex tangent, which has positive dimension. Extend to the inside near each boundary point.
- [Uniqueness from a relatively open patch of a smooth boundary](uniqueness-from-an-open-boundary-patch.md): the local one-sided extensions with the same trace agree on suitable overlapping collars.
- [Hartogs extension theorem](../hartogs-extension.md): after forming an extension away from a compact interior set with connected complement, fill the hole in complex dimension at least two.

## Expansion

Attach the compatible collar construction and the choice of a strongly convex interior compact set requested in Exercise 3.4.1 for the proof of Corollary 3.4.2, p. 128.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §3.4, Corollary 3.4.2 and proof, p. 128, including Exercise 3.4.1 for the compact interior set. The printed proof invokes the convex-hole case of Exercise 2.1.8; the more general compact-hole theorem is stated and proved as Theorem 4.3.1, p. 135, under connectedness of the complement.
