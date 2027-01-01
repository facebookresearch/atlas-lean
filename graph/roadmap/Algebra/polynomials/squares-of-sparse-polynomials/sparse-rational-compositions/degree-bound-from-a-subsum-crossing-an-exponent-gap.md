# Degree bound from a subsum crossing an exponent gap

Let $K=k(x,y)$ be a function field of one variable over an algebraically closed field $k$ of characteristic zero, with $[K:k(x)]=[K:k(y)]=\delta$ and $x,y$ nonconstant. Write $D(z)=[K:k(z)]$ for nonconstant $z$ and $D(z)=0$ for $z\in k^\times$. Suppose that for all integers $a,b$,

$$
D(x^a y^b)\ge \frac{\delta}{63}\max(|a|,|b|).
$$

Let $P,Q\in k[t]$ be nonzero with combined term count $\ell$, and let $M$ be the largest exponent in their supports. Take an integer $2\le j\le\ell$. Suppose a nonempty minimal vanishing subsum of the indexed expansion of $P(x)Q(y)-P(y)Q(x)$ has, in one and the same coordinate, an exponent at most $M/3^j$ and another greater than $M/3^{j-1}$. Minimal means that no nonempty proper subcollection sums to zero. Then

$$
M<\frac{63}{8}\,3^j\ell^4\delta.
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- Expand both products separately by distributivity. Each term has a sign, a nonzero scalar coefficient and a pair of exponents for $x,y$ in that order. Keep both occurrences when exponent pairs coincide.

## Proof depends on

- [Brownawell–Masser bound for a minimal vanishing sum](function-field-unit-bound.md)
- [Genus and exceptional places for two generators of equal degree](genus-and-exceptional-places.md)
- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md)
- [Order at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- Orders add under multiplication, change sign under inversion and vanish on nonzero constants. For nonconstant $z$ the sum of its positive orders is the degree of the pole divisor of $1/z$, and $k(1/z)=k(z)$. In characteristic zero the finite extension in this degree calculation is separable.
- For term counts $a_0,b_0$ of the two polynomials the indexed expansion has $2a_0b_0\le (a_0+b_0)^2/2$ terms.

## Expansion

Check the indexing of the unit bound against the source. Divide the subsum by one of the two terms witnessing the gap, so the other gives a nonconstant ratio. Use all zero and pole places of $x,y$ as one exceptional set.

## Sources

- Clemens Fuchs and Umberto Zannier, *Composite rational functions expressible with few terms*, J. Eur. Math. Soc. 14 (2012), 175–208, for the Laurent composition bound. The argument here uses the indexed terms of the cross product.
