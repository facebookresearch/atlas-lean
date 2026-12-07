# Precision

Unary normalized precision. For positive `n`, rounding `n / δ` up
requests tolerance `n / ceil (n / δ)`, which is at most `δ`. At `n = 0`,
the constant runtime bound requires an exact supported-input algorithm.
