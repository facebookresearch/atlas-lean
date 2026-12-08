# The DIMINISH update in odds

`topOdds c d p Y = p Y/(d p - c Y)`: with `d = e^{-Δ}`,
`c = 1 - e^{-Δ}` and `Y` the odds `F/(1 - F)` of the left CDF at `p`, the odds after lowering the
potential at `p` by `Δ` when `p > 0`, `0 < F < 1` and `d p - c Y > 0`. At a zero denominator
Lean's total division instead gives `0`; this does not realize a potential update.

Algorithm 3 of Jin et al. sets `Ψ̄_i(p) = Ψ_i(p) - Δ_i` for `0 < p ≤ ū`, with `Δ_i` the
decrement assigned to that buyer. Here `p > 0` and a positive denominator suffice for the
algebra; they do not make a price above the new support cutoff `ū` part of Algorithm 3.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Algorithm 3. This is its pointwise odds formula, extended by total division.
