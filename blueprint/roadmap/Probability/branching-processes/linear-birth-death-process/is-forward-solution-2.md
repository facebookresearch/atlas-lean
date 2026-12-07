# Forward equations of the linear birth–death process with killing

For a birth rate `b`, a
death rate `d` and a killing rate `κ` per individual and an initial number `n` of individuals,
`p t m` (for `t ≥ 0` the probability that the process has `m` individuals at time `t`) solves the
Kolmogorov forward equations from `n` individuals: `p 0` is the point mass at `n`, every value
`p t m` with `t ≥ 0` lies in `[0, 1]`, each `t ↦ p t m` is continuous on `[0, ∞)`, and for
`t > 0` it has the derivative `forwardRHS b d κ (p t) m`. The process jumps from `k` to `k + 1` at
rate `b k`, to `k - 1` at rate `d k` and to the cemetery at rate `κ k`; the cemetery carries the
mass `1 - ∑ m, p t m`.
