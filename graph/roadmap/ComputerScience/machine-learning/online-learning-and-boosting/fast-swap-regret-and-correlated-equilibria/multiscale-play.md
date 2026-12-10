# Multi-scale multiplicative weights

**Multi-scale multiplicative weights** (Peng–Rubinstein, STOC 2024,
arXiv:2310.19647, Algorithm 2): for `n ≥ 2` actions, a target `ε ∈ (0, 1]`, a
reward width `B > 0` and daily rewards in `[0, B]` over the horizon
`T = H^{2^S}`, the threads' current distributions and the learner's plays.
Each day, every thread plays the Hedge distribution of its current run — unit
weights updated by `Hedge.update` once per completed meta-day, at the tuned
rate `√(log n / H) / (H^{k-1} B)`, on the meta-day aggregated losses — and the
learner plays the uniform mixture of the threads' distributions. The block size
satisfies `4 (log n / ε²) ≤ H ≤ 66 (log n / ε²)`, i.e. `H = Θ(log n / ε²)`
with constants independent of `n` and `ε`.
