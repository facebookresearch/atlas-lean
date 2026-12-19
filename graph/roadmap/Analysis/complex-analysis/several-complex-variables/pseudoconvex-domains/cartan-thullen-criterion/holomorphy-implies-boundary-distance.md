# Holomorphic hulls preserve boundary distance in a domain of holomorphy

Let $U\subsetneq\mathbb C^n$ be a domain of holomorphy: there are no nonempty open sets $V,W$ with $V\subseteq U\cap W$, $W$ connected and not contained in $U$, for which every holomorphic function on $U$ agrees on $V$ with a holomorphic function on $W$. Then taking the holomorphic hull relative to $U$ preserves the distance to $\partial U$ for every nonempty $K$ relatively compact in $U$.

## Depends on

- [Holomorphic hull relative to a domain](relative-holomorphic-hull.md)
- [Preservation of distance to the boundary by holomorphic hulls](boundary-distance-condition.md)
- [Domain of holomorphy in complex coordinate space](../complete-reinhardt-domains/domain-of-holomorphy.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [A common polydisc that reaches the boundary from a holomorphic hull](../../../analytic-function-spaces/analytic-continuation-and-monodromy/a-common-polydisc-that-reaches-the-boundary-from-a-holomorphic-hull.md): supplies the common polydisc from the hull to a boundary point.
- [Holomorphic functions of several variables are smooth](../../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): holomorphic functions have derivatives of all orders.
- [Analytic At of differentiable On of mem nhds](../../holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): after translating a hull point to zero, the holomorphic function is analytic there, as required by the local Taylor expansion.
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): local Taylor agreement propagates to a fixed small connected ball about the hull point in the overlap, the same ball for every test function.
- [Eventually has Sum taylor Coeff](../../rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): after translation to the hull point, the Taylor expansion initially agrees with the given function locally.

## Expansion

Attach the transfer of the Cauchy coefficient bounds of Proposition 1.2.2 (p. 22) from $K$ to the hull point, which makes the Taylor series converge on the whole common polydisc, and the resulting continuation that agrees with the function near the hull point (Theorem 2.6.3, proof of (i) ⇒ (ii), pp. 100–101).

## Related topics

- [Cauchy estimates on a polydisc, for mixed derivatives](../../holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-le-of-polydis.md): Its mixed Fréchet bound contains a factor $k^k$ at order $k$; it is not the sharp multi-index coefficient bound for the prescribed polyradius.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.6, Theorem 2.6.3, pp. 100–101; Definition 2.6.1, p. 98. See §2.1, Definition 2.1.1, p. 47, for the common-extension condition.
