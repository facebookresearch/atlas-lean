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
- [A minimal relation crossing the small exponent block](a-minimal-relation-crossing-the-small-exponent-block.md): use at most twice the product of the two support sizes, counting signed terms before collecting them.
- [Contact of sparse quotients on a zero fibre](contact-of-sparse-quotients-on-a-zero-fibre.md): compare the full quotient with its small part when both belong to $k(h)$ and differ.

## Expansion

Compare the following reduction with the cited proof. Invert the quotient if
needed to make its denominator nonzero at zero. For a gap $(T,3T]$, truncate
both polynomials at $T$. In the absence of a mixed minimal subsum, descend
the truncated quotient by the conjugate test. If it equals the original,
induct on the strictly smaller term count. Otherwise compare orders on the
zero fibre, including when the original value at zero is nonzero.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, Theorem 1.4(ii), p. 179, §3, pp. 184–187, §4.1, pp. 192–194, §4.2, pp. 197–198, and §5.3, p. 204.
