# Cesàro limit of expected values along a finite Markov chain

Let `P` be a row-stochastic
matrix on a finite state space `S` whose only stationary distribution is `π`: every `w : S → ℝ`
with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Then for every real vector `v₀` with
`∑ i, v₀ i = 1` and every real vector `u`, the Cesàro means
`(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u ⬝ᵥ (v₀ ᵥ* P ^ k)` tend to `u ⬝ᵥ π` as `n → ∞`. When `v₀` is a
probability vector, `u ⬝ᵥ (v₀ ᵥ* P ^ k)` is the expected value of `u` after `k` steps of the chain
started from `v₀`, so the long-run average of these expectations is `u ⬝ᵥ π`.

## Sources

- derived here, from `tendsto_inv_smul_sum_range_vecMul_pow`, as `w ↦ u ⬝ᵥ w` is continuous and linear.
