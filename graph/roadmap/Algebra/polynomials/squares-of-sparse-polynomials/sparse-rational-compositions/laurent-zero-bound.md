# Degree estimate with a zero at zero

Let $k$ be algebraically closed of characteristic zero. Let $h(x)=x^e p(x)$ where $e\ge1$ is an integer, $p\in k[x]$ is nonconstant and $p(0)\ne0$. Suppose $h$ satisfies (H1) or (H2), and write $d=\deg h$.

Let $g\in k(t)$ have degree greater than one and let $f=g(h)=P/Q$, where $P,Q\in k[x]$, $Q\ne0$ and at least one of $P(0),Q(0)$ is nonzero. Let $\ell$ count the nonzero coefficients in the two polynomials separately, constants included, before any cancellation. Then the degree in lowest terms satisfies

$$
\deg f\le 2016\cdot5^\ell(d-1).
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [The two inner-factor conditions for Laurent polynomials](laurent-inner-normal-forms.md)
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [A gap between small and large exponents](gap-in-the-exponents.md), on the union of the two supports.
- [A conjugate controlling nonnegative exponents at a zero](conjugate-at-a-zero.md)
- [Brownawell–Masser bound for a minimal vanishing sum](function-field-unit-bound.md)
- [Genus and exceptional places for two generators of equal degree](genus-and-exceptional-places.md)
- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md)
- [Order at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Hajós’s multiplicity bound at a nonzero point](multiplicity-at-a-nonzero-point.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)

## Expansion

For the conjugate $y$ of Lemma 3.2, distinguish minimal vanishing subsums of $P(x)Q(y)-P(y)Q(x)$ mixing terms with two small exponents and other terms from the case of a small-part quotient in $k(h)$. Record the order estimates at zero and at a nonzero root of $p$, and the induction on the number of terms. Include the case $P(0)Q(0)\ne0$ as well as a zero or pole of $f$ at the origin.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, Theorem 1.4(ii), p. 179, §3, pp. 184–187, §4.1, pp. 192–194, §4.2, pp. 197–198, and §5.3, p. 204.
