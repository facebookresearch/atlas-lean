# D Rgap

The expression `-log(1 - x⁻²) - 2/(x² - 1)`. For `x > 1` it is the derivative of `Rgap`
(`hasDerivAt_Rgap`) and is negative (`dRgap_neg`); `dRgap x / x` is then the derivative of `Q`
(`hasDerivAt_Qgap`). It is a total function and is not a derivative everywhere: at `x = 1`, where
`Rgap` is not continuous, the formula gives `0`. It is the library's `RDeriv` at every real number
(`dRgap_eq_RDeriv`).

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", arXiv:1804.00480v2, Fact 1, part 1 (Appendix A.1).
