# Equivalence of separation and optimization for well-described polyhedra

For well-described rational polyhedra, strong optimization is solvable in oracle-polynomial time given a strong separation oracle, and conversely strong separation is solvable in oracle-polynomial time given a strong optimization oracle.

Let $(P; n, \varphi)$ be a well-described rational polyhedron in $\mathbb{R}^n$ with facet-complexity at most $\varphi \ge n + 1$.

1. (**Separation implies optimization**) There is an oracle-polynomial algorithm that, given $n$, $\varphi$, a vector $c \in \mathbb{Q}^n$, and access to a strong separation oracle for $P$, solves the strong optimization problem (`SOPT`) for $(P, c)$ in time and number of oracle calls polynomial in $n$, $\varphi$, and $\langle c \rangle$.
2. (**Optimization implies separation**) Conversely, there is an oracle-polynomial algorithm that, given $n$, $\varphi$, a vector $y \in \mathbb{Q}^n$, and access to a strong optimization oracle for $P$, solves the strong separation problem (`SSEP`) for $(P, y)$ in time and number of oracle calls polynomial in $n$, $\varphi$, and $\langle y \rangle$.

## Expansion

A complete expansion breaks this umbrella theorem into the following modular sub-results from Grötschel–Lovász–Schrijver Chapter 6:

- **Facet–vertex complexity bounds** (GLS Lemma 6.2.4): a polyhedron of facet-complexity $\varphi$ has vertex-complexity at most $4 n^2 \varphi$, and one of vertex-complexity $\nu$ has facet-complexity at most $3 n^2 \nu$, derived via Hadamard's determinant inequality and Cramer's rule.
- **Weak-to-strong reduction via rational rounding and simultaneous Diophantine approximation** (GLS §§5.3, 6.2–6.4): using LLL basis reduction (or continued fractions) to round an $\varepsilon$-approximate feasible or optimal point returned by the ellipsoid method to an exact rational point or affine hull equation of $P$.
- **Handling non-full-dimensional polyhedra** (GLS §6.4): sliding-objective ellipsoid iterations that iteratively discover linearly independent equations satisfied by $P$ and project onto the affine hull of $P$ until full-dimensionality holds.
- **Optimization-to-separation via polarity** (GLS Theorem 6.4.9): shifting a known feasible point (or certifying emptiness) to place $0 \in P$, applying (1) to the polar $P^\circ$ using the optimization oracle for $P$ as the separation oracle for $P^\circ$, and decoding a separating hyperplane.

## Depends on

- [Well-described polyhedra and separation/optimization oracles](well-described-polyhedra-and-oracles.md)
- [The separation and optimization problems for a convex body](separation-and-optimization-problems.md)

## Proof depends on

- [The ellipsoid method finds a point](../../../Analysis/convex-analysis-and-variations/ellipsoid-method/ellipsoid-run-finds-point.md)
- [Vertices of standard-form polyhedra have small denominators](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/vertices-of-standard-form-polyhedra-have-small-denominators.md)
- [Near-optimal points round to optimal vertices](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/near-optimal-points-round-to-optimal-vertices.md)
- [Polarity of separation and optimization](polarity-of-separation-and-optimization.md)
- [Separation and optimization are polynomially equivalent for convex bodies](separation-optimization-equivalence-for-convex-bodies.md)
- [Strong separation and optimization for a solvable class of rational polytopes](strong-problems-for-rational-polytopes.md)

## Remarks

The two pages from the 1981 paper listed above cover only part of what this statement asserts. Theorem (3.1), p. 177, is about classes of convex bodies, which carry a known ball and are therefore bounded and full-dimensional, and Theorem (3.8), p. 180, is about full-dimensional rational polytopes. A well-described polyhedron may be unbounded or lower-dimensional, and the paper shows on pp. 179-180 that the weak optimization problem cannot be solved from a strong separation oracle without the ball, so those two theorems do not by themselves give the statement above, which is the form of the book's §6.4, Theorem (6.4.9).

## Sources

- M. Grotschel, L. Lovasz and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1 (1981), 169-197, <https://doi.org/10.1007/BF02579273>, read in the published version as deposited in an institutional repository; locators are the journal's printed pagination: Theorem (3.1), p. 177, and Theorem (3.8), p. 180.
- M. Grotschel, L. Lovasz and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 2nd corrected ed., Springer, 1993, §6.4, Theorem (6.4.9), <https://doi.org/10.1007/978-3-642-78240-4>. (Not consulted: no readable copy was reachable.)
