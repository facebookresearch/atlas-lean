# `Rgap` is the library's `R`

`-x log(1 - x⁻²) = x log(x²/(x² - 1))` at every real `x`.
This is an identity of total real expressions, with division by zero giving `0`, `log 0 = 0` and
`log x = ln |x|` for `x ≠ 0`: at `x = 0` and `x² = 1` both sides are `0`, and for `0 < |x| < 1`
both logarithms are of negative numbers.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", arXiv:1804.00480v2, Fact 1, writes `R(p) = -p ln(1 - p⁻²)` and uses it for `p ∈ (1, ∞)`; Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous pricing", arXiv:1811.00763, Program (P1), constraint (C2), writes the same function as `p ln(p²/(p² - 1))` for `p ∈ (1, ∞)`. The extension to all real `x` is not in either source.
