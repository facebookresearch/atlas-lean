# Polynomials splitting into linear factors

Whether a polynomial splits depends on its coefficients and on the ring in which the factors are sought. Splitting permits repeated factors.

## Meaning and tests

- [Splitting over the coefficient semiring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L36 "Polynomial.Splits")
- [Recovering a split polynomial from its multiset of roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L299 "Polynomial.Splits.eq_prod_roots")
- [Root count with multiplicity detects splitting](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L379 "Polynomial.splits_iff_card_roots")
- [An irreducible split polynomial has degree at most one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L175 "Polynomial.Splits.natDegree_le_one_of_irreducible")
- [A quadratic with a root in its coefficient field splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L662 "Polynomial.Splits.of_natDegree_eq_two")

## Divisibility and coefficient changes

- [Testing divisibility by a split polynomial with root multiplicities](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L605 "Polynomial.Splits.dvd_iff_roots_le_roots")
- [Splitting is preserved by mapping coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L84 "Polynomial.Splits.map")
- [Descending a split factorization through an injective coefficient map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L340 "Polynomial.Splits.of_splits_map_of_injective")

## Related articles

- [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md)
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Coprimality test for polynomial separability](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), chapter 2, “Splitting fields,” p. 28, and equation (4), p. 31.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [Field Extensions, definition of splitting](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/fields.xml#L952-L964), for polynomials over a field.
