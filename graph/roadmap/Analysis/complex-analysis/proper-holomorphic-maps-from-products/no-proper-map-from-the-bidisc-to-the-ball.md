# There is no proper holomorphic map from the unit bidisc to the Euclidean unit ball

Write $\mathbb D^2=\{(z,w): |z|<1,\ |w|<1\}$ and $\mathbb B^2=\{(z,w):|z|^2+|w|^2<1\}$. No holomorphic map $\mathbb D^2\to\mathbb B^2$ is proper. In particular there is no holomorphic bijection between them with holomorphic inverse. The nonexistence concerns maps in this direction, without assuming injectivity, surjectivity, or boundary extension.

## Depends on

- [Properness by compact inverse images](proper-map-by-compact-preimages.md)
- [Open unit disc](../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Montel's theorem](../cauchy-theory/normal-families/montel.md): for $w_j$ approaching a boundary point of the second disc, take successive subsequences for the two bounded scalar components of $f(\cdot,w_j)$.
- [Boundary cluster values characterize properness between bounded Euclidean domains](boundary-cluster-test-for-properness.md): properness places the values of each resulting holomorphic slice limit on the unit sphere.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../cauchy-theory/maximum-modulus-principle.md): a holomorphic map into complex Euclidean space with norm identically one is constant, by strict convexity or by the scalar maximum principle after a unitary change of coordinates.
- [Weierstrass convergence theorem for derivatives](../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): the derivatives of the slices converge to zero on this subsequence. Apply the same argument to each subsequence to obtain zero boundary limits for the first partial derivative as a function of $w$. It extends by zero to the circle and vanishes inside by the maximum principle. Interchanging the coordinates forces the other partial derivative to vanish as well.
- [Holomorphic maps of several complex variables are analytic](../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): for fixed $z$ the first-coordinate derivative is holomorphic in $w$, since the complex differential of an analytic map is analytic and can be evaluated on the first coordinate vector. The boundary modulus estimate therefore applies to this derivative slice.
- [Is const of mfderiv eq zero](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/is-const-of-mfderiv-eq-zero-2.md): vanishing of both complex partials makes the differential zero on the connected open bidisc, so the map is constant. The preimage of its singleton value would be the entire noncompact bidisc.
- [The continuous image of a compact space is compact](../../../Topology/compactness/compact-image.md): a biholomorphism is proper because its inverse maps compact sets to compact sets.

## Related topics

- [No proper holomorphic map from the unit disc to the complex plane](../geometric-function-theory/not-exists-differentiable-on-ball-is-com.md): the nonexistence result for the disc mapping to the whole plane has neither the product-source hypothesis nor this bounded target.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.4, Theorem 1.4.4, p. 33, Proposition 1.4.6, p. 34, and proof of Theorem 1.4.4, pp. 35–36. Pinned Mathlib gives the [boundary modulus estimate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/AbsMax.lean#L404 "Complex.norm_le_of_forall_mem_frontier_norm_le") for functions continuous on the closure. For analyticity of the differential see [AnalyticOnNhd.fderiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L277 "AnalyticOnNhd.fderiv").
