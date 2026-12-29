# Closedness of sums with bounded square length

Let $P\subseteq\mathbb R^n$ be a polytope with vertices in $\mathbb Z_{\ge0}^n$, and write $2P=\{2a:a\in P\}$. For $B=P$ or $2P$ let $V_B$ consist of the real polynomials in $n$ variables whose nonzero coefficients occur only at exponent vectors in $B$. Give these spaces the Euclidean topology on their coefficients.

For any positive integer $r$, the following subset of $V_{2P}$ is closed:

$$
\left\{\sum_{i=1}^{r}p_i^2:p_1,\ldots,p_r\in V_P\right\}.
$$

Zero polynomials are allowed among the $p_i$, so this is a bound of at most $r$ squares, not a requirement of minimal length $r$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md), with a bound on the number of summands here.

## Proof depends on

- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md), for the lines in the domain and target of the sum-of-squares map.
- [A continuous map from a compact space to a Hausdorff space is closed](../../../../Topology/compactness/maps-from-compact-to-hausdorff/closed-map.md)
- Finite-dimensional real projective spaces are compact and Hausdorff. The sum-of-squares map is continuous, homogeneous of degree two and nonzero away from the zero tuple. Its values are pointwise nonnegative.

## Sources

- Lynn Chua, Daniel Plaumann, Rainer Sinn and Cynthia Vinzant, [*Gram Spectrahedra*](https://arxiv.org/pdf/1608.00234v3), arXiv:1608.00234v3 (2 May 2018), §1, the support convention, scaled simplex, Proposition 1.1 and Definition 1.3(c), pp. 3–4; §3, Proposition 3.11(a) and its proof for the image of the sum-of-squares map, p. 13. The [arXiv record](https://arxiv.org/abs/1608.00234v3) lists *Contemporary Mathematics* 697 (2017), 81–105.
- Mathlib, [`Projectivization.continuous_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Projectivization.lean#L56-L57 "Projectivization.continuous_iff") for continuity out of projective space with its quotient topology.
