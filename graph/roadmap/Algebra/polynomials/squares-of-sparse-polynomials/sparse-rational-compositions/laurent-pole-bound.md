# Degree estimate with a pole at zero

Let $k$ be algebraically closed of characteristic zero. Let $h(x)=p(x)/x^e$ with $p\in k[x]$, $p(0)\ne0$ and integers $d=\deg p>e>0$. Suppose $h$ satisfies (H1) or (H2) and $h\ne ax^n+b+cx^{-n}$ for all $a,b,c\in k$ and integers $n\ge1$.

Let $g\in k(t)$ have degree greater than one and let $f=g(h)=P/Q$, where $P,Q\in k[x]$, $Q\ne0$ and at least one of $P(0),Q(0)$ is nonzero. Let $\ell$ count the nonzero coefficients in the two polynomials separately, constants included, without requiring coprimality. Then the degree after cancellation satisfies

$$
\deg f\le 2016\cdot5^\ell(d-1).
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [The two inner-factor conditions for Laurent polynomials](laurent-inner-normal-forms.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [A gap between small and large exponents](gap-in-the-exponents.md), on the union of the two supports.
- [A conjugate controlling all integer exponents at a pole](conjugate-at-a-pole.md)
- [Brownawell–Masser bound for a minimal vanishing sum](function-field-unit-bound.md)
- [Genus and exceptional places for two generators of equal degree](genus-and-exceptional-places.md)
- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md)
- [Order at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Shortening a presentation by a vanishing exponent block](shortening-a-presentation-by-a-vanishing-exponent-block.md)
- [Degree bound from a subsum crossing an exponent gap](degree-bound-from-a-subsum-crossing-an-exponent-gap.md)
- Any finite indexed zero sum splits into minimal nonempty zero sums by repeatedly removing a smallest nonempty vanishing subcollection until nothing remains.
- For integers $m\ge1$, $m^4(3/5)^m\le72$. Check $1\le m\le8$ directly. From $m=8$ onwards the ratio of successive terms is at most $(9/8)^4(3/5)<1$.
- The degree after cancellation does not exceed the largest exponent of the displayed numerator and denominator.

## Expansion

Choose a presentation of least term count among those with at least one nonzero constant coefficient. Check the exponent gap against the source, using the union of the supports for the gap and counting terms separately for the unit estimate. For the conjugate $y$ in (8), split the cross product into minimal zero sums. If each lies in one of the four small and large exponent blocks, regroup by the $x$-exponent to contradict minimality. Otherwise use the crossing estimate and $\delta\le d-1$.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, Theorem 1.4(ii), p. 179, §3, pp. 184–187, §4.1, pp. 192–194, and §5.2, pp. 199–204.
