# Triangular Virtual Value quantile Price

Let `q = θ.r / (θ.v + θ.r)`. For `0 < u < 1` with `u ≠ q`, the value-side rule
`triangularVirtualValue θ` at the price `quantilePrice (triLaw θ) u` of quantile `u` is the right
slope of the raw revenue curve of `triLaw θ` at `u`: `θ.v` if `u < q` and `-θ.r` if `u > q`.
