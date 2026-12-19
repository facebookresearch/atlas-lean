# Nonnegativity of a finite product

In a partially ordered commutative monoid with zero, suppose 0 ≤ 1 and multiplication on the left by a nonnegative element is monotone. If every entry of a list is nonnegative, its product is nonnegative.

## Idea

The empty product starts at one. Appending nonnegative factors never introduces a negative sign.

## Statements

- [Nonnegativity of a finite product](statement.md) — `List.prod_nonneg`.

## In Mathlib

- [In a nontrivial canonically ordered commutative semiring without zero divisors, a list product is positive exactly when every entry is positive — `CanonicallyOrderedAdd.list_prod_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Ring/List.lean#L24 "CanonicallyOrderedAdd.list_prod_pos")
- [In the same class of semirings, a multiset product is positive exactly when every member is positive — `CanonicallyOrderedAdd.multiset_prod_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Ring/Multiset.lean#L26 "CanonicallyOrderedAdd.multiset_prod_pos")
