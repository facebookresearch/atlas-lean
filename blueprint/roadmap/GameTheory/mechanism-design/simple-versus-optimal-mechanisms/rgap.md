# Rgap

The function `R(x) = -x log(1 - x⁻²)` of Jin, Lu, Tang and Xiao. For `x > 1` it is positive,
strictly decreasing, tends to `∞` at `1⁺` and to `0` at `∞` (`Rgap_pos`, `strictAntiOn_Rgap`,
`tendsto_Rgap_nhdsGT_one`, `tendsto_Rgap_atTop`). It is the library's `R` at every real number
(`Rgap_eq_R`).

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", arXiv:1804.00480v2, Section 3.2 (the relaxed constraint (C3.2)) and Fact 1.
