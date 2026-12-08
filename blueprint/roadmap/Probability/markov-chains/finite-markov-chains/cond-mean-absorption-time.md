# Mean conditional absorption time

For a stochastic matrix `P` on `{0, …, M}` and states
`i`, `k`, the series `∑_{t ≥ 0} (1 - P^t(i, k) / π)`, where `π = absorptionProb P i k` is the
limit of `P^t(i, k)` (Lean's `tsum`, `0` when the series does not converge). When the endpoints
`0` and `M` are absorbing, `k` is one of them, `π > 0` and `τ` is the first time at which the
chain is at an endpoint, `P^t(i, k) / π` is read as `P_i(τ ≤ t ∣ X_τ = k)`, so that the series is
the tail-sum formula for the mean `E_i[τ ∣ X_τ = k]` of the absorption time conditioned on
absorption at `k`.
