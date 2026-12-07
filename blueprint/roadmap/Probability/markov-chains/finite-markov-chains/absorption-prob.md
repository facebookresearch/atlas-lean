# Absorption probability

For a stochastic matrix `P` on `{0, …, M}` and states `i`, `k`,
the limit `lim_{t → ∞} P^t(i, k)` of the `t`-step transition probabilities (Lean's `limUnder`, a
junk value when the limit does not exist). For an absorbing state `k`, `P^t(i, k)` is read as the
probability that the chain started at `i` has been absorbed at `k` by time `t`, and its limit as
the probability that the chain is eventually absorbed at `k`.
