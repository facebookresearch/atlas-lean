# A zero bound for irreducible nonnegative ternary forms

Let $m$ be a positive integer and let $p\in\mathbb R[x,y,z]$ be homogeneous of degree $m$, nonnegative on $\mathbb R^3$ and irreducible over $\mathbb R$. Let $Z(p)$ consist of the points $[a:b:c]\in\mathbb{RP}^2$ with $p(a,b,c)=0$, counting each point once. Then $Z(p)$ is finite and

$$
|Z(p)|\le\max\left\{\frac{m^2}{4},\frac{(m-1)(m-2)}{2}\right\}.
$$

Irreducibility over $\mathbb C$ is not assumed.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)
- The two-square criterion for an irreducible real polynomial that factors over the complex numbers (Lemma 3.1, p. 5).
- [Bézout's theorem (with multiplicity)](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/bezout-multiplicity.md)
- Finiteness of the intersection of two complex plane curves without a common component and positivity of the multiplicity at each intersection.
- [Fermat's theorem at a local minimum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)
- [Vanishing to order at least two via first partial derivatives](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/two-le-order-at-iff.md)
- The singular-point bound for an irreducible complex projective plane curve, as used in the second case of Proposition 3.2.

## Expansion

Separate the two cases according to factorization over $\mathbb C$. In the reducible case formalize Lemma 3.1, identify the two real forms of degree $m/2$ and check that they have no common curve component before using Bézout. In the irreducible case pass from a real minimum to the vanishing of each first partial derivative, then count singular points on the complex curve.

## Sources

- M.-D. Choi, T. Y. Lam and B. Reznick, [*Real Zeros of Positive Semidefinite Forms. I*](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0171/LOG_0008.pdf), *Math. Z.* **171** (1980), 1–26, p. 1 for the counting convention and Lemma 3.1 and Proposition 3.2 with their proofs, p. 5.
