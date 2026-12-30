# Mergelyan’s polynomial approximation theorem

Let $K$ be a compact subset of the complex plane whose complement in the plane is connected. Let $f:K\to\mathbb C$ be continuous. If $f$ is holomorphic on the interior of $K$, then for every $\varepsilon>0$ there is a polynomial $P\in\mathbb C[z]$ such that

$$|P(z)-f(z)|<\varepsilon\qquad\text{for every }z\in K.$$

No extension of $f$ to a neighborhood of $K$ is assumed. When $K$ has empty interior the holomorphy condition imposes no restriction.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness is for the usual topology of the complex plane.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): it is the complement of $K$, not $K$ itself, that must be connected.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): $f$ is continuous on all of $K$ with its subspace topology.
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): take the interior in the plane.
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): complex differentiability is required only on this open interior.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the approximant is a polynomial in $z$ alone, with complex coefficients.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): one polynomial must control the error uniformly throughout $K$.

## Proof depends on

- [Radial smoothing away from the complement](radial-smoothing-away-from-the-complement.md)
- [Integrating the Cauchy kernel replacements](integrating-the-cauchy-kernel-replacements.md)
- [Polynomial approximation with connected complement](rational-approximation-with-prescribed-poles/polynomial-approximation-with-connected-complement.md)

## Expansion

Combine radial smoothing and the integrated kernel estimate to obtain a neighbourhood-holomorphic approximant with error at most a constant times the modulus of continuity. Check the statement against Theorem B.31. The square-root argument replaces the need for a univalent distortion estimate.

## Related topics

- [Polynomial approximation on a compact set with connected complement](rational-approximation-with-prescribed-poles/polynomial-approximation-with-connected-complement.md): the case of this theorem where $f$ is holomorphic on a neighborhood of $K$.
- [Runge's theorem](../../../approximation-theory/runge.md): this form of Runge’s theorem assumes analyticity on a neighborhood and gives rational approximants without poles on the compact set. It does not prove the interior-only assertion.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=213), v4.5 (December 9, 2026), Appendix B, Theorem B.31 and the paragraphs immediately before and after it, printed p. 213. The appendix states the theorem without proof and notes the closed-interval specialization.
