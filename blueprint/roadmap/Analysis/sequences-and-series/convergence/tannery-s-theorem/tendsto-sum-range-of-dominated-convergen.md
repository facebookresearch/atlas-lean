# Tannery's theorem for sums of growing length

Let `G` be a complete normed additive group,
`𝓕` a filter on `α`, `F : α → ℕ → G`, `g : ℕ → G`, `n : α → ℕ` and `bound : ℕ → ℝ`. If `bound` is
summable, `n x → ∞` along `𝓕`, `F x k → g k` along `𝓕` for every `k`, and eventually along `𝓕`
`‖F x k‖ ≤ bound k` for all `k < n x`, then `∑_{k < n x} F x k → ∑' k, g k` along `𝓕`.

## Sources

- derived here from Tannery's theorem, `tendsto_tsum_of_dominated_convergence`.
