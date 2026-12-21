# Polynomial approximation characterizes simply connected plane domains

Let $U\subseteq\mathbb C$ be a nonempty connected open set, possibly the whole plane. The following are equivalent:

1. $U$ is simply connected.
2. For each holomorphic $f:U\to\mathbb C$ there is a sequence of complex polynomials that converges to $f$ uniformly on every compact subset of $U$. The same sequence must work for all these compact sets.
3. For every nonempty compact $K\subset U$, its polynomial hull is contained in $U$, where

$$\widehat K=\{p\in\mathbb C: |P(p)|\le\sup_{z\in K}|P(z)|\ \text{for every complex polynomial }P\}.$$

The last condition concerns the hull in the whole plane. It does not require $\widehat K=K$.

## Depends on

- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): in the plane domain all continuous loops must be contractible in the domain.
- [Runge domains](../../several-complex-variables/long-and-fatou-bieberbach-domains/is-runge.md): in one complex variable the approximation property uses polynomials, not rational functions with finite poles outside the compact set.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the test polynomials and approximants are one-variable polynomials with complex coefficients.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compact sets are taken inside the given open set; the empty compact set imposes no test.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): each polynomial is bounded on the compact set, and the hull tests its own supremum there.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of $U$ in its subspace topology.
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md): holomorphy means complex differentiability at each point of the open set.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): the error in (2) tends to zero in this norm on each fixed compact set.
- [Polynomial hull of a compact planar set](../../polynomial-hulls-in-one-variable/polynomial-hull.md): the planar hull in (3), with the same polynomial tests.

## Proof depends on

- [Exterior winding characterizes simply connected plane domains](exterior-winding-characterizes-simply-connected-plane-domains.md): use the exterior index test in both directions, for (1) to (2) and (3) to (1).
- [Chordal distance on the Riemann sphere](../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md): take the complement of $U$ in the compact sphere, including $\infty$.
- [Rational approximation with poles in the given neighborhood](../../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/rational-approximation-with-prescribed-poles/rational-approximation-with-poles-in-the-neighborhood.md): only the surrounding cycle assertion is needed. For a separation $E\sqcup S$ of the spherical complement with $\infty\in S$, take the compact set $E$ in the open plane set $U\cup E$. The cycle in $U$ of index one on $E$ contradicts the exterior index test.
- [A single sequence of rational functions with prescribed poles approximates on every compact subset](../../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/runge-exhaustions/compact-uniform-rational-approximation.md): for (1) to (2), use $\{\infty\}$ as pole set for the connected spherical complement. This gives one sequence, also when $U=\mathbb C$.
- [Nonconstant complex polynomials have a root](../../../../Algebra/zeros-of-polynomials/real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md): after cancellation, a nonconstant denominator would give a finite pole.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): for (2) to (3), bound $|z-p|$ on $K$ when approximating $1/(z-p)$ for $p\notin U$. Test the hull with $1-(z-p)P(z)$ for an approximating polynomial $P$.
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md): for (3) to (1), the trace of a finite cycle is a finite union of compact path images.
- [The planar polynomial hull fills exactly the bounded complementary components](../../polynomial-hulls-in-one-variable/hull-fills-bounded-components.md): take $K$ to be the trace of a nonempty cycle in $U$. Every $p\notin U$ lies in the unbounded component of $\mathbb C\setminus K$.
- [First derivative of a Cauchy-type integral](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): differentiate each path index off the trace, using density one.
- [Fundamental theorem of contour integration](../../cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): apply the primitive $-1/(\zeta-p)$ on each smooth piece to obtain zero total derivative of the index.
- [A function with zero derivative on a region is constant](../../cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): the index is constant on the unbounded complementary component, which is open and connected.
- [Winding numbers vanish near infinity](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): for the finitely many paths the indices vanish simultaneously outside a compact set, fixing that constant at zero.

## Related topics

- [Runge's theorem](../../../approximation-theory/runge.md): this compact-set theorem allows a denominator that is nonzero on the compact set. It does not by itself supply polynomial approximants on the domain.
- [Riemann mapping theorem](riemann-mapping-normalized.md): the normalized Riemann mapping theorem identifies a proper simply connected plane domain with the unit disc; here all three conditions also include the whole plane.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), v1.10 (5 November 2026), [§9.3, Definition 9.3.1, p. 214](https://www.jirka.org/ca/ca.pdf#page=214), [Theorem 9.3.5 and Corollary 9.3.6, pp. 215–216](https://www.jirka.org/ca/ca.pdf#page=215), for the hull, its bounded complementary components and the three equivalent conditions.
- In the same edition, [Definition 4.3.1, p. 99](https://www.jirka.org/ca/ca.pdf#page=99) and [Corollary 6.3.5, pp. 159–160](https://www.jirka.org/ca/ca.pdf#page=159) relate the exterior index to homotopy. [Lemma 6.3.7, pp. 160–163](https://www.jirka.org/ca/ca.pdf#page=160) and [Theorem 6.3.8, p. 163](https://www.jirka.org/ca/ca.pdf#page=163) give the surrounding cycle and connected-complement criterion. See [Corollary 9.2.6, p. 213](https://www.jirka.org/ca/ca.pdf#page=213) for approximation on open sets and [Theorem 3.3.11, p. 81](https://www.jirka.org/ca/ca.pdf#page=81) for the polynomial root theorem.
- The residual polynomial in (2) to (3) is an alternative to continuing the limit across the hull. For (3) to (1) the direct trace argument uses [Proposition 4.1.3, pp. 95–96](https://www.jirka.org/ca/ca.pdf#page=95) on winding numbers, rather than first separating the spherical complement.
