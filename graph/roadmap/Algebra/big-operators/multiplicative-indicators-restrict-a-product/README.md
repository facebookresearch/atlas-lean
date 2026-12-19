# Multiplicative indicators restrict a product

Let S be finite, with fᵢ functions into a commutative monoid, arguments xᵢ and sets Tᵢ. Suppose the conditions xᵢ ∈ Tᵢ are decidable. Multiplying the Tᵢ-indicators of fᵢ evaluated at xᵢ over S gives the product of fᵢ(xᵢ) over just the indices satisfying the condition.

## Idea

The discarded factors are all identities.

## Statements

- [Multiplicative indicators restrict a product](statement.md) — `Finset.prod_mulIndicator_eq_prod_filter`.

## In Mathlib

- [Splitting a finite product according to a decidable condition — `Finset.prod_ite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Piecewise.lean#L64 "Finset.prod_ite")
- [Extending a product to a finite type using identity factors — `Fintype.prod_extend_by_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L58 "Fintype.prod_extend_by_one")
