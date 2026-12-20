# Measurability of derivatives

Let $E,F$ be normed spaces over a nontrivially normed field $K$, with $F$ complete. Equip $E$ with a measurable structure containing its open sets and the continuous linear maps $E→F$ with their Borel structure. For every map $f:E→F$, its Fréchet derivative as a function of the base point is measurable, using the zero map wherever $f$ has no derivative.

## Idea

A pointwise derivative need not vary continuously. Measurability still lets one test where it belongs to a Borel set of linear maps.

## Statements

- [The derivative is a measurable operator-valued function](the-derivative-is-a-measurable-operator-valued-f.md) (`measurable_fderiv`)

## In Mathlib

- [Measurability along a fixed direction for continuous functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LineDeriv/Measurable.lean#L44 "measurable_lineDeriv") (`LineDeriv/Measurable`)
