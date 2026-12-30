# The Pythagoras number is unchanged on passing from polynomials to rational functions

Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate, and let $k(t)$ be the fraction field of $k[t]$. For a commutative ring $A$, write $p(A)$ for the least positive integer $n$ such that every finite sum of squares in $A$ is a sum of $n$ squares in $A$, or $\infty$ if no such integer exists. Then

$$
p(k[t])=p(k(t)).
$$

This compares the two rings in the variable $t$, not either one with the coefficient field $k$.

## Depends on

- [Field](../field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../domain.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Pythagoras number of a field or ring](pythagoras-number.md)

## Proof depends on

- [The Pythagoras number under quotient and localization](quotients-and-localizations.md)
- [Anisotropic sums of squares descend from rational functions to polynomials](anisotropic-square-descent.md)
- [An isotropic sum of squares represents every polynomial](isotropic-polynomial-squares.md)

## Proof

Localization gives $p(k(t))\le p(k[t])$. If $p(k(t))=\infty$, this already forces equality. Otherwise put $n=p(k(t))$, and let $f\in k[t]$ be a finite sum of polynomial squares. Its image in $k(t)$ is a sum of $n$ squares. If the only $n$-tuple over $k$ whose squares sum to zero is the zero tuple, anisotropic descent gives a representation of $f$ by $n$ polynomial squares. If there is a nonzero such tuple, the isotropic result gives the same conclusion for every polynomial, without needing the rational representation. Thus $p(k[t])\le n$.

## Related results

- [Every element of the fraction field is a quotient of embedded elements](../integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258, DOI `10.1016/j.jalgebra.2014.11.026`. In arXiv:1303.1005v2, the standing assumption and invariant are on p. 3, (2.1); the ring definition and localization inequality are in (2.2) and (2.2)(2), p. 4. Hu records the equality in (2.2)(3), p. 4, attributing it to the Cassels–Pfister theorem and citing Lam, Theorem IX.1.3.
