# Refuse Prob

The real number `μ.real (Iio p) = (μ (Iio p)).toReal`. For a probability law it is the
probability of refusing the price `p` (a tie accepts). For a general measure it is the real value
of the mass of values strictly below `p`, not necessarily a probability (twice the point mass at
`0` gives `2` at `p = 1`), and it is `0` when that mass is infinite, since `toReal ∞ = 0`.
