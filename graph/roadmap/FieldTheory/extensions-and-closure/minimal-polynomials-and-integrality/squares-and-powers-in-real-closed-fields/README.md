# Squares and powers in real closed fields

Real closedness singles out polynomial equations that already have roots in the coefficient field. Two useful families are the quadratics that test whether an element is a square and the binomials that ask for an odd-power root. No order has to be chosen to state the field property. Once a compatible order is given, it identifies exactly which elements are squares.

## Recognizing the field

- [Real closed field](real-closed-field.md)
- [An ordered-field test for real closedness](ordered-field-test.md)

## Squares and power equations

- [Nonnegative elements are exactly the squares](nonnegative-squares.md)
- [Odd natural powers attain every field element](odd-natural-powers.md)
- [Every square has a root for each nonzero integer exponent](integer-powers-of-squares.md)

## An example

- [The real numbers form a real closed field](the-real-field.md)

## Related results

- [When a field admits an order](../../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/field-orderability.md)
- [Ordering of a commutative ring by a prime cone](https://github.com/facebookresearch/atlas-lean/blob/4674843b4fa1354b42b7edf45a581fac219cfae2/graph/roadmap/Algebra/ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/ring-ordering.md)
- [Level of a field or ring](https://github.com/facebookresearch/atlas-lean/blob/9d0e435cba16cd92eb4ad2edb0335357c3f86d3b/graph/roadmap/Algebra/rings-and-fields/levels-and-pythagoras-numbers/level.md)
- [Pythagoras number of a field or ring](https://github.com/facebookresearch/atlas-lean/blob/9d0e435cba16cd92eb4ad2edb0335357c3f86d3b/graph/roadmap/Algebra/rings-and-fields/levels-and-pythagoras-numbers/pythagoras-number.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1, Theorem 1.2.12, pp. 9–10; Definitions 1.4.4 and 1.4.9, Remark 1.4.7(b), Proposition 1.4.8 and Example 1.4.10, pp. 13–14, for the field and ordered-field criteria and the example of the real numbers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the real closed field predicates and power-root results](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L45-L117) and [the real field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Real.lean#L15-L23).
