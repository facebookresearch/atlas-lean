# The induced order on units

Let a monoid carry a preorder. For units $u,v$, the comparison of their values in the monoid holds if and only if $u\le v$ in the induced preorder on units.

## Idea

There is no need to compare the inverse components: the order is pulled back along the function forgetting the inverse.

## Statements

- [The induced order on units](statement.md) — `Units.val_le_val`.

## In Mathlib

- [In a commutative monoid whose multiplication preserves the preorder, multiplication of units inherits that compatibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Units.lean#L27 "Units.isOrderedMonoid")
