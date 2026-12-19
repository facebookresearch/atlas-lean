# Nonnegativity of a finite product

In a partially ordered commutative monoid with zero, suppose $0\le 1$ and multiplication on the left by a nonnegative element is monotone. If every entry of a list is nonnegative, its product is nonnegative.

## Idea

The empty product is nonnegative because $0\le 1$. If $0\le a$ and the remaining product is $p\ge 0$, monotonicity of left multiplication by $a$ gives $0=a\cdot 0\le a\cdot p$. This proves the claim one factor at a time.

## Statements

- [Nonnegativity of a finite product](statement.md) — `List.prod_nonneg`.

## In Mathlib

- [In a nontrivial canonically ordered commutative semiring without zero divisors, a list product is positive exactly when every entry is positive — `CanonicallyOrderedAdd.list_prod_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Ring/List.lean#L24 "CanonicallyOrderedAdd.list_prod_pos")
- [In the same class of semirings, a multiset product is positive exactly when every member is positive — `CanonicallyOrderedAdd.multiset_prod_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Ring/Multiset.lean#L26 "CanonicallyOrderedAdd.multiset_prod_pos")
- [A finite indexed product is nonnegative when each indexed factor is nonnegative — `Finset.prod_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/GroupWithZero/Finset.lean#L34 "Finset.prod_nonneg")
- [A multiset of nonnegative entries has nonnegative product, counting repetitions — `Multiset.prod_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/GroupWithZero/Multiset.lean#L27 "Multiset.prod_nonneg")
