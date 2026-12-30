# Squares and powers in real closed fields

A field $F$ is real closed if $-1$ is not a finite sum of squares, for every element $a$ at least one of $a$ and $-a$ is a square, and every odd-degree polynomial over $F$ has a root in $F$. This formulation is a property of the field, without a choice of order.

## Idea

The sign condition relates quadratic equations to orderability ([When a field admits an order](../../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/field-orderability.md)), while the odd-degree condition asks for roots already in the given field. Once a compatible order is specified, its nonnegative elements are precisely the squares. Neither condition asks that all polynomials split.

## Statements

- [Real closed field](real-closed-field.md)
- [An ordered-field test for real closedness](ordered-field-test.md) — recovers the field property from assumptions about a chosen order and odd-degree polynomials.
- [Nonnegative elements are exactly the squares](nonnegative-squares.md) — identifies the positive cone together with zero for any compatible order.
- [Odd natural powers attain every field element](odd-natural-powers.md) — uses odd-degree roots for the binomial equation with an arbitrary right-hand side.
- [Every square has a root for each nonzero integer exponent](integer-powers-of-squares.md) — treats nonzero integral exponents for a square, with the field convention for inversion.
- [The real numbers form a real closed field](the-real-field.md) — supplies the real numbers as an example.
- [Polynomials over a real closed field factor into linear and positive quadratic factors](polynomial-factorization.md) — uses the extension by a square root of $-1$.
- [A polynomial over a real closed field has constant sign on an interval without roots](constant-sign-between-roots.md) — follows from the factorization.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1, Theorem 1.2.12, pp. 9–10; Definitions 1.4.4 and 1.4.9, Remark 1.4.7(b), Proposition 1.4.8 and Example 1.4.10, pp. 13–14, for the field and ordered-field criteria and the example of the real numbers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the real closed field predicates and power-root results](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L45-L118) and [the real field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Real.lean#L15-L23).
