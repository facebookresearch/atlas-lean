# Strict derivative of a sum

Let $E$ and $F$ be normed spaces over a nontrivially normed field. If $f,g:E→F$ have strict Fréchet derivatives $A,B$ at $x$, then their pointwise sum has strict derivative $A+B$ at $x$.

## Idea

The increments add, as do their linear parts. Even with both endpoints moving towards the base point, the sum of the two approximation errors stays small relative to their separation.

## Statements

- [Strict derivative of a sum](strict-derivative-of-a-sum.md) (`HasStrictFDerivAt.add`)

## In Mathlib

- [Adding strict derivatives in one variable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Add.lean#L49 "HasStrictDerivAt.add") (`Deriv/Add`)
- [A constant function has zero derivative along every filter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Const.lean#L36 "hasFDerivAtFilter_const") (`FDeriv/Const`)
- [Scaling a strict derivative by a fixed scalar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Add.lean#L55 "HasStrictFDerivAt.const_smul") (`FDeriv/Add`)
