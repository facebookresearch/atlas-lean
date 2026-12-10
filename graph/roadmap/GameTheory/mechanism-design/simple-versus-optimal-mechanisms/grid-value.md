# Values of the grid instance

The `m + 1` values `gridValue U us δ m : Fin (m + 1) → ℝ`:
the top bidder `0` has value `1/δ - 1`, and bidder `k + 1` (for `k < m`) has the grid value
`u (k+1)`. The definition takes no `GridParams`; at `δ = 0`, with division by zero taken as zero,
the top value is `-1`, outside the nonnegative domain of the program.
