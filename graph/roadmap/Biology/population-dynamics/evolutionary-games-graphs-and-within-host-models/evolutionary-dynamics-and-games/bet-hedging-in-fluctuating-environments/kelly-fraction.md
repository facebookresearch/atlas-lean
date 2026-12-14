# Kelly fraction of the two-environment bet-hedging model

With two environments and two
phenotypes, indexed `0` and `1`, a fitness matrix `o` and the probability `p` of environment `0`,
the Kelly fraction is `f_Kelly(p) = max 0 (min 1 ℓ(p))`, where
`ℓ(p) = (1 - p) o₀₁ / (o₀₁ - o₀₀) + p o₁₁ / (o₁₁ - o₁₀)` is `kellyLinear o p`, with `x / 0 = 0`.
So `f_Kelly(p)` is `ℓ(p)` when `0 ≤ ℓ(p) ≤ 1`, `0` when `ℓ(p) < 0` and `1` when `ℓ(p) > 1`.

## Sources

- O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Appendix A.
