# Eventual fraction of a passenger beside a real number of other cells

For real `δ`, the
kernel sends a real `z` to the measure on `ℝ` that adds a point mass of weight `max (δ ^ z, 0)` at
one to Lebesgue measure on `(0, 1]` weighted by `max (z (1 - δ) (1 - x (1 - δ)) ^ (z - 1), 0)`,
with real powers. At natural `z` it is `fractionLaw z δ` (`fractionKernel_natCast`), which for
`0 ≤ δ < 1` and `z ≥ 1` is the law of the eventual fraction of a surviving passenger that arose
beside `z` other cells in the large-time model of a linear birth–death process with
`δ = d / b` (`PassengerMutationFraction.eventual_passenger_fraction`). For `0 < δ ≤ 1` and real
`z ≥ 0` it is a probability measure (`fractionKernel_univ`) with atom `δ ^ z` at one
(`fractionKernel_singleton_one`) and distribution function `1 - (1 - α (1 - δ)) ^ z` on
`0 ≤ α < 1` (`fractionKernel_Iic`).
