# Newton polygons admitting polynomial or Laurent parametrizations

Let $K$ be an algebraically closed field. Let $Q\subset\mathbb R^2$ be a convex polygon of positive area whose vertices belong to $\mathbb Z^2$. Each edge determines an inward normal ray: its direction is perpendicular to the edge and points into the polygon. Write $s(Q)$ for the number of distinct such rays with a negative coordinate in their direction vector. Thus the quadrant against which the directions are tested is the **closed** quadrant $\mathbb R_{\ge0}^2$.

For a pair $\rho=(f,g)$ of nonzero rational functions of $t$, not both constant, let $C_\rho$ be the Zariski closure in $(K^\times)^2$ of the points $(f(t),g(t))$ for $t\in K^\times$ at which both values are defined and nonzero. The Newton polygon $N(C_\rho)$ is the convex hull of the exponent vectors of the nonzero terms in an irreducible Laurent equation for $C_\rho$. The choice of equation determines this polygon only up to translation by a vector in $\mathbb Z^2$.

With equality of polygons understood up to this translation:

- There exists a pair $\rho$ with $f,g\in K[t]$ and $N(C_\rho)=Q$ if and only if $s(Q)=1$.
- There exists a pair $\rho$ with $f,g\in K[t,t^{-1}]$ and $N(C_\rho)=Q$ if and only if $s(Q)\in\{1,2\}$.

## Depends on

- [Lattice polygon](../../../../Geometry/discrete-geometry/part-01/pick-s-theorem/lat-poly.md) supplies the integer vertices; convexity and positive area give the two-dimensional polygons in the theorem.
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md) specifies the hypothesis on $K$.
- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md), read in the multiplicative monoid of the domain $K[x^{\pm1},y^{\pm1}]$, gives the irreducible Laurent equation for $C_\rho$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives $K[t]$, whereas [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md) gives $K[t,t^{-1}]$ for one variable and the coordinate ring $K[x^{\pm1},y^{\pm1}]$ of the torus for two.
- [Zariski Closure](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/affine-tangent/zariski-closure.md) gives closure by vanishing equations, taken here in the torus rather than in the whole affine plane.
- [Newton polygon of a finite set of exponents](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/bernstein-s-theorem-on-sparse-polynomial-systems/newton-polygon.md) allows the integer exponents of a Laurent equation, extending the [Newton polygon](../newton-polygon.md) for ordinary bivariate polynomials.

## Proof depends on

- [Principal divisors on the rational function field have degree zero](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/principal-divisors-on-the-rational-function-fiel/has-principal-divisors.md) gives the balancing identity for the two coordinate functions on $\mathbb P^1$, so Theorem 1.1 (v3, p. 2) identifies the inward normal rays with the nonzero order directions and rules out all of them lying in the closed nonnegative quadrant.
- Lemma 4.1 and (4.1) describe the parametrizations by products of powers of polynomials with pairwise coprime homogenizations; negative orders for polynomial coordinates can only occur at infinity, and for Laurent coordinates only at zero or infinity.
- Proposition 3.1 provides a [Birational map](../../../../AlgebraicGeometry/varieties-and-projective-geometry/rational-maps-and-birational-maps/birational-maps-and-the-cremona-group/birational-map.md) for the generic choice used in the converse, so the construction realizes the polygon of the image curve itself.

## Expansion

Formalize the two existence criteria of D'Andrea and Sombra, Theorem 1.7, for positive-area lattice polygons.

## Sources

- Carlos D'Andrea and Martín Sombra, [*The Newton polygon of a rational plane curve*](https://doi.org/10.1007/s11786-010-0045-2), *Mathematics in Computer Science* **4** (2010), no. 1, 3–24. Locators for [arXiv:0710.1103v3](https://arxiv.org/abs/0710.1103v3): torus, implicit equation and polygon conventions, pp. 1–2; Theorem 1.7, p. 5; Proposition 3.1, p. 15; Lemma 4.1 and (4.1), p. 18; proof of Theorem 1.7, p. 24.
- Mathlib, [LaurentPolynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Laurent.lean#L85 "LaurentPolynomial"), for the one-variable Laurent polynomial ring.
