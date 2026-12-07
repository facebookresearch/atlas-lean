# Repetition counts

For `0 < ε` and `0 < δ < 1`, both the block width `k = ⌈4 / ε²⌉₊` and the number of
blocks `s = ⌈(32/9) ln(1/δ)⌉₊` are positive. Rounding up adds less than one in each case:
`k < 4 / ε² + 1` and `s < (32/9) ln(1/δ) + 1`.
