# The projective zero threshold and a sign-changing square factor

Let $m$ be a positive integer. Let $p\in\mathbb R[x,y,z]$ be homogeneous of degree $m$ and nonnegative on $\mathbb R^3$. Write $Z(p)$ for its set of distinct zeros in $\mathbb{RP}^2$ and put

$$
\alpha(m)=\max\left\{\frac{m^2}{4},\frac{(m-1)(m-2)}{2}\right\}.
$$

The following are equivalent:

1. $Z(p)$ has more than $\alpha(m)$ points, meaning it contains a finite subset of cardinality greater than $\alpha(m)$.
2. $Z(p)$ is infinite.
3. There is a real homogeneous polynomial $h$ in three variables which takes both positive and negative values on $\mathbb R^3$ and for which $h^2$ divides $p$ in $\mathbb R[x,y,z]$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Infinitely many projective zeros of a sign-changing form](projective-zeros-of-an-indefinite-form.md)
- [Superadditivity of the threshold for ternary forms](superadditivity-of-the-zero-threshold.md)
- [A zero bound for irreducible nonnegative ternary forms](real-zeros-of-an-irreducible-ternary-form.md)

## Proof depends on

- [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)
- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md) with weight one on every variable.
- [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)
- [Bézout's theorem (with multiplicity)](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/bezout-multiplicity.md)
- [Fermat's theorem at a local minimum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)
- A nonzero real linear form whose zero hyperplane is contained in the zeros of a nonnegative real polynomial divides it to order at least two (Proposition 2.3, pp. 3–4).
- Decomposition into homogeneous components and cancellation of a nonzero factor in a polynomial ring over a field.
- Continuity of real polynomial functions and density of the complement of the zero set of a nonzero polynomial in $\mathbb R^3$.
- The product rule for partial derivatives and the common-component criterion for complex projective plane curves.

## Expansion

Use the sign-change result for the implication from divisibility to infinitude. For the converse from the numerical threshold, separate the zero polynomial, the quadratic case and the induction on degree. In each induction step with $p\ne0$, write $p=uq$, where $u$ is a nonzero nonnegative homogeneous factor of positive degree $e$ (possibly a square). Check that $q$ is homogeneous of degree $m-e$ by decomposing it into homogeneous parts and cancelling $u$ in each unwanted degree. Treat a constant quotient separately. Establish $q\ge0$ first where $u>0$. Show that this set is dense, since a polynomial vanishing on an open box vanishes identically by the univariate root bound in each coordinate. Use continuity of $q$ to extend nonnegativity to $u=0$.

For semidefinite irreducible factors combine the irreducible bound with superadditivity. For an indefinite factor follow the common-component argument with a first partial derivative on pp. 6–7, including the case in which the derivative of the common factor vanishes.

## Sources

- M.-D. Choi, T. Y. Lam and B. Reznick, [*Real Zeros of Positive Semidefinite Forms. I*](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0171/LOG_0008.pdf), *Math. Z.* **171** (1980), 1–26, p. 1, Proposition 2.3, pp. 3–4, Proposition 2.5, p. 4, Proposition 3.2, p. 5, (3.4), p. 6, and Theorem 3.5 with its proof, pp. 6–7.
