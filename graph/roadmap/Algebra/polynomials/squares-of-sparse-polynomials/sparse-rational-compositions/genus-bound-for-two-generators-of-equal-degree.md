# Genus bound for two generators of equal degree

Let $K$ be a function field of one variable over an algebraically closed field
$k$ of characteristic zero, and let $x,y\in K\setminus k$ satisfy
$K=k(x,y)$ and $[K:k(x)]=[K:k(y)]=\delta$. Then the genus $\gamma$ of $K$
satisfies

$$
\gamma\le(\delta-1)^2.
$$

Here $y$ must generate $K$ over $k(x)$, not just have the same pole degree as $x$.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Finite extensions of a rational function field](../../../../NumberTheory/function-fields/algebraic-function-fields-in-one-variable/finite-extensions-of-a-rational-function-field.md)
- [Generated subfields](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Genus of a finite separable extension of a rational function field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/stichtenoth-genus-exists.md)

## Proof depends on

- [Curve function fields over a perfect field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-function-fields-from-a-transcendental-elem/is-curve-over-of-transcendental-of-perfe.md): use $x$ as a transcendental element.
- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md): the pole divisors $D_x,D_y$ both have degree $\delta$.
- [Riemann–Roch theorem over a perfect field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/the-riemann-roch-theorem-for-the-function-field/riemann-roch.md): the field of constants is $k$.
- [Riemann's equality in large degree, from Riemann–Roch](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/ell-eq-degree-add-one-sub-genus-ff-of-ri.md): take $D=nD_x+(\delta-1)D_y$ with $n$ sufficiently large.
- [The degree of a simple algebraic extension is the degree of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-simple-algebraic-extension.md): the minimal polynomial of $y$ over $k(x)$ has degree $\delta$.
- [Powers of the generator form a basis of a simple algebraic extension](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/power-basis-of-a-simple-algebraic-extension.md): separate the powers of $y$ in a relation over $k(x)$.
- [A linearly independent family is no larger than a finite spanning set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md): compare the independent monomials with a basis of $L(D)$.

## Expansion

Check the hypotheses of the Castelnuovo estimate cited on p. 193. For a
Riemann–Roch proof, use the rectangle $0\le i\le n$, $0\le j<\delta$ of
monomials $x^i y^j$, including the single row when $\delta=1$.

## Sources

- C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*, J. Eur. Math. Soc. 14 (2012), §2, p. 182, and §4.1, pp. 193–194, DOI 10.4171/JEMS/299.
