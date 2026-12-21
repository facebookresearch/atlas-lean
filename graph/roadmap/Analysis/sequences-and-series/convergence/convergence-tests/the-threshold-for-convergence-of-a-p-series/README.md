# The threshold for convergence of a p-series

For real $p$, the real sequence $n↦1/n^p$ indexed by the naturals is summable if and only if $1<p$, with Mathlib’s total real-power and division conventions at zero.

## Idea

The initial term cannot affect convergence. The decisive comparison is between the large-index tail and the integral of a negative power.

## Statements

- [Reciprocal real powers on the natural numbers](reciprocal-real-powers-on-the-natural-numbers.md) (`Real.summable_one_div_nat_rpow`)

## In Mathlib

- [The complex-exponent summability criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/PSeriesComplex.lean#L26 "Complex.summable_one_div_nat_cpow") (`Analysis/PSeriesComplex`)
