# Add QT

Rational addition without reduction: for operands `x = (a⁺ - a⁻) / b` and
`y = (c⁺ - c⁻) / d` it returns the numerator parts `a⁺ d + b c⁺` and `a⁻ d + b c⁻` and the
denominator `b d`, using five multiplications and two additions. Components of the first operand
are always the first (shorter-growth) multiplicand. The result denotes `qval x + qval y` when both
denominators are positive (`addQT_qval`); otherwise it need not: `1/0 + 1/1` returns a zero
denominator and denotes `0`, not `1`.
