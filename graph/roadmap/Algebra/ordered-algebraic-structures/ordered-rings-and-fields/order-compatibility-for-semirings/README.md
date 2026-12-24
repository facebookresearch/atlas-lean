# Order compatibility for semirings

A partially ordered semiring satisfies the ordered-ring compatibility condition when addition preserves inequalities on both sides, zero is at most one, and multiplication on either side by a nonnegative element preserves inequalities.

## Idea

The restriction to nonnegative multipliers is essential: unlike addition, arbitrary multiplication need not preserve an inequality.

## Statements

- [Order compatibility for semirings](statement.md) — `IsOrderedRing`.
- [Twice a product is at most the sum of the squares](twice-a-product-and-the-sum-of-squares.md)

## In Mathlib

- [Pulling back compatibility of the ring operations with order — `Function.Injective.isOrderedRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/InjSurj.lean#L26 "Function.Injective.isOrderedRing")
- [Order compatibility on the multiplicative opposite of an ordered semiring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Opposite.lean#L27 "MulOpposite.instIsOrderedRing")
- [Componentwise order on a product of ordered semirings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Prod.lean#L23 "instIsOrderedRingProd")
- [In a preordered semiring, a nonpositive left multiplier reverses ≤ if each inequality b ≤ a admits a remainder a = b + d, nonnegative left multipliers are monotone, and right addition preserves and reflects ≤ — `mul_le_mul_of_nonpos_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L64 "mul_le_mul_of_nonpos_left")
- [The separate condition that zero is at most one — `ZeroLEOneClass`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ZeroLEOne.lean#L24 "ZeroLEOneClass")
