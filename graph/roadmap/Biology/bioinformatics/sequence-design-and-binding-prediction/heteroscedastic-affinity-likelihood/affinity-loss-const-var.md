# The affinity loss under a constant variance

On measured affinities `b i`, a constant
predicted variance `v` turns the affinity loss into the sum of squared residuals divided by `2 v`,
plus the constant `n log (2π v) / 2` for `n` examples. The identity holds at `v = 0` too, where both
sides are `0` by Lean's conventions; reading the loss as least squares needs `v ≠ 0`
(`isMinOn_affinityLoss_const_var_iff`).
