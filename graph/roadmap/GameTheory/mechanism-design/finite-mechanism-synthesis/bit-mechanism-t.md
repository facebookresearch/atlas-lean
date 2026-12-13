# Bit Mechanism T

The bit-level construction of the mechanism. On every binary instance it computes, for each
type `θ`, the raw sums `addQT (u θ o) (v o)` over all outcomes, scans them with
`firstArgmaxByT ltQT` using raw cross-multiplied comparisons, and returns the
outcome found together with the raw entry `v o` at that outcome as the payment to the agent. When
every denominator is positive, the outcome is the least maximizer of the rational objective and
the payment entry denotes the payment of the rational construction (`bitMechanismT_ret`).
