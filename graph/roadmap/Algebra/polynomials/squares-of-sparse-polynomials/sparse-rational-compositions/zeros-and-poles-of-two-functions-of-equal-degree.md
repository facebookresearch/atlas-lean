# Zeros and poles of two functions of equal degree

Let $K$ be a function field of one variable over an algebraically closed field
$k$ of characteristic zero. Let $x,y\in K\setminus k$ with
$[K:k(x)]=[K:k(y)]=\delta$. Let $S$ be the set of places $v$ of $K/k$ at
which $\operatorname{ord}_v(x)\ne0$ or $\operatorname{ord}_v(y)\ne0$.
Then $S$ is finite and

$$
|S|\le4\delta.
$$

Count each place once, with no multiplicity. This bound does not require
$K=k(x,y)$ or disjoint supports.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Finite extensions of a rational function field](../../../../NumberTheory/function-fields/algebraic-function-fields-in-one-variable/finite-extensions-of-a-rational-function-field.md)
- [Generated subfields](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Order at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md): use $x,y$ and their reciprocals, which generate the same respective rational subfields.
- [Residue fields of the rational function field have finite degree over `K`](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/principal-divisors-on-the-rational-function-fiel/finite-residue-field.md)
- [Residue fields in a finite extension](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-function-fields-from-a-transcendental-elem/finite-residue-field-restrict.md): each place in a pole divisor contributes at least one to its degree.

## Expansion

Check the place count against the application on pp. 193–194. Bound the size
of the union by the sum of the four support sizes, not by an equality.

## Sources

- C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*, J. Eur. Math. Soc. 14 (2012), §2, p. 182, and §4.1, pp. 193–194, DOI 10.4171/JEMS/299.
