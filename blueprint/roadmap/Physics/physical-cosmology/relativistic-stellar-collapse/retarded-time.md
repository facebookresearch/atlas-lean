# Retarded Time

If `M > 0` and `τ < C - 4M/3`, the surface radius `r` exceeds `2M`. The arrival time
of an outgoing radial signal in retarded coordinates is
`u = schwarzschildTime M C τ - r - 2M log(r/(2M) - 1)`, up to the same time origin.
For `0 ≤ r < 2M` the total expression instead uses `log(1 - r/(2M))`; at `r = 2M`
it subtracts just `2M` from `schwarzschildTime M C τ` since `Real.log 0 = 0`.
These values at and below `2M` do not describe outgoing signals received at infinity.
