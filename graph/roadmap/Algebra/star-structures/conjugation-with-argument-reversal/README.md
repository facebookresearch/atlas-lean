# Conjugation with argument reversal

For a function from an additive group to a commutative semiring with star-ring structure, conjugation-negation sends $f$ to the function with value $f(-x)^*$ at $x$.

## Idea

Applying conjugation-negation twice recovers the original function: negating the input twice restores its argument, and taking star twice restores its value.

## Statements

- [Conjugation with argument reversal — definition](statement.md) (`conjneg`)

## In Mathlib

- [Compare nonnegativity before and after conjugation-negation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Star/Conjneg.lean#L26 "conjneg_nonneg")
