# Arrival time of type `l` in a lineage

`τ'_l = W n 0 + ⋯ + W n (l - 1)`, the time at which
the lineage of founder `n` enters type `l`, so `τ'_0 = 0`. In `IsNeutralPhase` it is meaningful
for `l ≤ k + 1`; `τ'_{k+1}` is the arrival time of the first growing type.

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2 (`τ'_{l+1} = ∑_{i=0}^{l} Exp(u_i)`).
