# Elementwise and uniform inseparability exponents

Let $K$ be a commutative ring with identity and $L$ an associative unital $K$-algebra with structure map $i$. Set $q=\max(1,\operatorname{char} K)$. A uniform exponent is a nonnegative integer $e$ for which $a^{q^e}$ belongs to $i(K)$ for every $a\in L$. When there is such a number, the exponent of the algebra is the least one. The definition concerns membership in the image; it does not require an injective structure map.

## Idea

For a purely inseparable extension of fields, an individual element enters the base field after a suitable $q^n$th power. The point of a uniform exponent is to choose the same $n$ before the element is specified. Finite dimension bounds the degrees of the minimal polynomials and hence bounds the element exponents.

## Statements

- [One exponent for an entire algebra](one-exponent.md)
- [The minimal-polynomial degree from the exponent of an element](degree-at-an-element.md) — computes the minimal-polynomial degree from an individual exponent.
- [A uniform exponent bounds every element exponent](comparing-exponents.md) — compares that individual exponent with a common one when a common one exists.
- [Finite purely inseparable extensions have a uniform exponent](finite-extensions.md) — proves existence of a uniform exponent for a finite-dimensional purely inseparable extension.

## Background

- [The elementwise power test for pure inseparability](../power-test.md)
- [Pure inseparability tested by the shape of every minimal polynomial](../minimal-polynomial-test.md)
- [Degree of a finite purely inseparable extension](../degree.md)

## Sources

- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/FieldTheory/PurelyInseparable/Exponent.lean`, lines 52, 147, 208 and 213.
- Keith Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), Appendix B, Theorem B.3 and its proof, p. 14, for the minimal-polynomial shape for non-base elements of a finite purely inseparable field extension in positive characteristic.
