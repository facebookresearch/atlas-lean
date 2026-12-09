# One grid term of the price constraint

Under `GridParams`, let `k < m` and `p > 1`.
Write `θ = (1 - 2ζ)²`, `ρₖ = gridBase U us m k`, and `w = u (k+1)` and `q = θ ρₖ / w` for the value
and capacity of grid bidder `k + 1`. Then `log (1 + (if p ≤ w then w q / (p (1 - q)) else 0))` is
at most `(R w - R (u k)) / p` if `p ≤ w`, and at most `0` otherwise.
