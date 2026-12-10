# `dRgap` is the library's `RDeriv`

`-log(1 - x⁻²) - 2/(x² - 1) =
log(x²/(x² - 1)) - 2/(x² - 1)` at every real `x`. This is an identity of total real expressions,
with division by zero giving `0`, `log 0 = 0` and `log x = ln |x|` for `x ≠ 0`: at `x = 0` both
sides are `2`, and at `x² = 1` both are `0`.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", arXiv:1804.00480v2, Fact 1, part 1 (Appendix A.1): `R'(p) = p Q'(p) < 0` for `p ∈ (1, ∞)`. The source states the derivative only on that interval; the all-real identity of the two expressions is not in the source.
