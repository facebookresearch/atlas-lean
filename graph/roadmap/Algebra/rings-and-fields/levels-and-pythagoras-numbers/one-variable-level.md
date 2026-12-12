# Level is unchanged in four one-variable constructions

For a field $k$ of characteristic different from two and an indeterminate $t$, the polynomial ring, rational function field, formal power series ring and formal Laurent series field have the following levels:

$$s(k[t])=s(k(t))=s(k)=s(k[[t]])=s(k((t))).$$

The equality includes the case of infinite level.

## Depends on

- [Field](../field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../domain.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Level of a field or ring](level.md)

## Proof depends on

- [Level cannot increase along a ring homomorphism](level-under-maps.md)
- [Levels and Pythagoras numbers of a valuation ring](valuation-rings.md)

## Expansion

The missing inputs are the behavior of level under evaluation on the polynomial and power series rings, the polynomial-to-fraction-field comparison for level, and identification of the Laurent series field as the fraction field of the power series valuation ring.

## Related results

- [Fraction classes of an integral domain form a field](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The fraction field of the power series ring over a field](https://github.com/facebookresearch/atlas-lean/blob/d9c733b272052b8552fe1a55b5481666fb003a7c/graph/roadmap/RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/field-of-fractions.md)

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), arXiv:1303.1005v2, (2.2)(5), p. 4, first display, combining (2)–(4).
