# Tannery's theorem for sums of growing length, with a geometric bound

Let `𝓕` be a filter
on `α`, `F : α → ℕ → ℝ`, `g : ℕ → ℝ`, `n : α → ℕ`, `C : ℝ` and `0 ≤ r < 1`. If `n x → ∞` along `𝓕`,
`F x k → g k` along `𝓕` for every `k`, and eventually along `𝓕` `|F x k| ≤ C r ^ k` for all
`k < n x`, then `∑_{k < n x} F x k → ∑' k, g k` along `𝓕`.

## Sources

- derived here from `tendsto_sum_range_of_dominated_convergence`.
