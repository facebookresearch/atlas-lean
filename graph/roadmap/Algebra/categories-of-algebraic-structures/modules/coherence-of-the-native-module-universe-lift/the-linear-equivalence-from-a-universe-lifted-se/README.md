# The linear equivalence from a universe-lifted semimodule

Let $R$ be a semiring and $M$ a left $R$-semimodule. Replace the carrier of $M$, in universe $v$, by its copy in universe $\max(v,w)$ for any universe level $w$. Addition, zero and scalar multiplication in the copy use the corresponding operations of $M$. There is an $R$-linear equivalence from this copy to $M$ that removes the wrapper; its inverse wraps each element of $M$.

## Idea

Moving a carrier to a larger universe changes where it can be used as an object, not the linear combinations of its elements. Unwrapping a sum of scaled vectors gives precisely the sum of the unwrapped scaled vectors.

Source: Mathlib, [`ULift.moduleEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ULift.lean#L145 "ULift.moduleEquiv").

## Statements

- [The linear equivalence from a universe-lifted semimodule](statement.md)

## In Mathlib

- [`ULift.smulLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ULift.lean#L37 "ULift.smulLeft") — the action when the scalar, rather than the module, is lifted.
