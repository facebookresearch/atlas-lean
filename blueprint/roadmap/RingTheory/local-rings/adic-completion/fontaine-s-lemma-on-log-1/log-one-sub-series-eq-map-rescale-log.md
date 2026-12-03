# Log One Sub Series eq map rescale log

For a field `K` with `[Algebra ℚ K]` and a commutative `K`-algebra `P`, the series
`logOneSubSeries` with `inv n` the image of `(n : K)⁻¹` is the image in `P⟦X⟧` of Mathlib's
`log(1 + X)` over `K` (`PowerSeries.log K`) at `-X`, i.e. of the series `log(1 - X)` over `K`.
