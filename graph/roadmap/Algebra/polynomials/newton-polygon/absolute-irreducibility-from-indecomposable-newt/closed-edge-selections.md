# Integral summands from closed selections of edge vectors

Let a convex lattice polygon in $\mathbb R^2$ have clockwise edge sequence $n_1e_1,\ldots,n_me_m$, with each $e_i$ primitive. Up to translation, an integral summand is specified by the edge sequence $k_1e_1,\ldots,k_me_m$, allowing zero vectors, exactly when

$$k_i\in\mathbb Z,\qquad 0\le k_i\le n_i\quad(1\le i\le m),\qquad \sum_{i=1}^m k_i e_i=(0,0).$$

The complementary summand uses $(n_i-k_i)e_i$ in the same cyclic order. A **proper** decomposition exists precisely when there is a selection satisfying the display other than the all-zero selection and the full selection $k_i=n_i$ for all $i$. A segment can contribute a pair of opposite nonzero vectors; one should not require three nonzero directions in each selection.

## Depends on

- [Integral Minkowski decompositions](integral-decomposition.md)
- [Primitive directions and the edge sequence of a lattice polygon](oriented-lattice-edges.md)
- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md)
- [Convex polygons](../../../../Geometry/convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-polygon.md)

## Proof depends on

- [Splitting lattice edges by supporting lines](splitting-lattice-edges-by-supporting-lines.md): use the same outward normal in both summands, including for segments and points.
- [Realizing a closed list of lattice steps](realizing-a-closed-list-of-lattice-steps.md): take partial sums for the selected list and for its complement.
- [Primitive directions and the edge sequence of a lattice polygon](oriented-lattice-edges.md): a common choice of starting vertex fixes the translation.
- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md): the sum of the two finite hulls is again a lattice polytope.

## Expansion

Formalize the test of Gao–Lauder, Lemma 13 (p. 13), including zero selections, complementary selections and segment summands.
Check the convention for a segment traversed twice against the discussion on pp. 12–13.

## Sources

- S. Gao and A. G. B. Lauder, [*Decomposition of Polytopes and Polynomials*](https://arxiv.org/pdf/math/0012099v1), arXiv:math/0012099v1 (12 December 2000), §4.1, Lemma 13 and its proof, p. 13, and the proper-decomposition test immediately following it; the zero-vector convention is on p. 12. Published in *Discrete & Computational Geometry* 26 (2001), 89–104.
