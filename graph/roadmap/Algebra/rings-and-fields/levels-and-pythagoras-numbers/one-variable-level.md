# Level is unchanged in four one-variable constructions

Let $k$ be a field of characteristic different from two, and let $t$ be an indeterminate. Write $k[t]$ for the polynomial ring, $k(t)$ for its fraction field, $k[[t]]$ for the formal power series ring, and $k((t))$ for its fraction field, the formal Laurent series field. For each of these rings and for $k$, let $s(A)$ denote the least positive integer $n$ for which $-1$ is a sum of $n$ squares in $A$, or $\infty$ if no such integer exists. Then

$$s(k[t])=s(k(t))=s(k)=s(k[[t]])=s(k((t))).$$

In particular, if $-1$ is not a sum of squares in $k$, it is not a sum of squares in any of the four constructions.

## Depends on

- [Field](../field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Level of a field or ring](level.md)

## Proof depends on

- [The polynomial ring has the level of its coefficient field](polynomial-level-at-zero.md)
- [A rational function representation of minus one descends to constants](rational-minus-one-descent.md)
- [Level cannot increase along a ring homomorphism](level-under-maps.md)
- [The power series ring has the level of its coefficient field](power-series-level-at-zero.md)
- [The power series ring is the Laurent series valuation ring](power-series-valuation-ring.md)
- [Levels and Pythagoras numbers of a valuation ring](valuation-rings.md)

## Remarks

Taking the constant term gives the polynomial and power series comparisons. On the rational function side, constants give $s(k(t))\le s(k)$, while descent of each finite representation of $-1$ gives the reverse inequality. This recovers the level comparison in the Cassels–Pfister result quoted by Hu. On the Laurent series side, apply the equality of levels for a valuation ring and its fraction field to $k[[t]]\subseteq k((t))$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, see the standing convention and (2.1), p. 3, and (2.2)(5), p. 4, first display, combining (2)–(4).
