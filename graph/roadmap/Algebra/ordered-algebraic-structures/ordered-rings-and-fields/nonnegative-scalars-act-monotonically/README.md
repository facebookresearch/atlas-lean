# Nonnegative scalars act monotonically

Let $R$ and $M$ be preordered types, let $R$ have a zero, and let $a\mathbin{\bullet}x$ denote a specified scalar multiplication $R\times M\to M$. The nonnegative-scalar monotonicity condition says that for all $a\in R$ and $x,y\in M$, if $0\le a$ and $x\le y$, then $a\mathbin{\bullet}x\le a\mathbin{\bullet}y$. No action laws are assumed.

## Idea

This is monotonicity in the vector for a fixed scalar, not necessarily monotonicity in the scalar.

## Statements

- [Nonnegative scalars act monotonically](statement.md) — `PosSMulMono`.

## In Mathlib

- [For a multiplicative action of a linearly, strictly ordered semifield on a partially ordered additive commutative group, monotonicity for nonnegative scalars implies order reflection for positive scalars — `PosSMulMono.toPosSMulReflectLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Module/Field.lean#L29 "PosSMulMono.toPosSMulReflectLE")
- [On a linearly, strictly ordered semifield, the nonnegative-rational action is strictly monotone in the argument for every positive scalar — `LinearOrderedSemifield.toPosSMulStrictMono_rat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Module/Rat.lean#L51 "LinearOrderedSemifield.toPosSMulStrictMono_rat")
- [Restricting the ordered module structure to nonnegative scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Nonneg/Module.lean#L73 "Nonneg.instIsOrderedModule")
