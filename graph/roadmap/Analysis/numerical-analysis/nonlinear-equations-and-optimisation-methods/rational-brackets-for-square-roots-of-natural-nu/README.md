# Rational brackets for square roots of natural numbers

Let $n$ be a natural number and $p$ a positive natural precision. Set $q=\lfloor\sqrt{np^2}\rfloor/p$. Then $q≤\sqrt n<q+1/p$, with $q$ viewed as a rational number in the reals.

## Idea

The integer square root rounds down at the enlarged scale. Dividing by the precision rescales the one-unit rounding interval.

## Statements

- [An enclosure of width one over the precision](an-enclosure-of-width-one-over-the-precision.md) (`Nat.realSqrt_mem_Ico`)

## In Mathlib

- [The rational approximation computed using the integer square root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Rat/NatSqrt/Defs.lean#L26 "Nat.ratSqrt") (`Data/Rat/NatSqrt/Defs`)
