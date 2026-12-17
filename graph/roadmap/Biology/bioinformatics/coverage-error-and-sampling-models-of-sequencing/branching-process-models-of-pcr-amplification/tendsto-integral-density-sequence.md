# Convergence of the density sequences around the threshold cycle

Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1`, and
fix the initial count `z₀`. Along `K = (1 + v) ^ m`, the random sequences
`k ↦ density v K U z₀ (m + k)`, `k ∈ ℤ` (with cycle index `(m + k).toNat`, so `0` for
`m + k < 0`), converge in distribution in `ℤ → ℝ` with the product topology to
`k ↦ limitFunction v ((1 + v) ^ k linearLimit v U z₀)`: for every bounded continuous
`G : (ℤ → ℝ) → ℝ` the expectations of `G` converge. Where `linearLimit v U z₀ ≥ 0`,
`limitFunction_pow_mul` identifies the entry `k ≥ 0` of the limit with
`(meanMap v)^[k] (limitFunction v (linearLimit v U z₀))`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Corollary 1 and Eq. (6), https://doi.org/10.1007/s00285-017-1154-1.
