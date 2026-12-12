# ComBat's empirical Bayes estimates are a joint fixed point of the conditional posterior means

**ComBat's empirical Bayes estimates are a joint fixed point of the conditional posterior
means.** Let `Z` be standardized data and `i` a batch with `n` samples. From the gene-wise
standardized batch means `γ̂' h` and variances `δ̂'² h` (divisor `n - 1`), the method of moments
gives the prior mean `γ̄` and variance `τ̄²` (divisor `G - 1`) of the locations and, from the mean
`V` and variance `S²` (divisor `G - 1`) of the `δ̂'² h` over the genes, the inverse-gamma
hyperparameters `λ̄ = (V² + 2 S²) / S²` and `θ̄ = (V³ + V S²) / S²`. If `S² > 0`, then `λ̄ > 2`,
`θ̄ > 0`, and `λ̄`, `θ̄` match the inverse-gamma mean `θ̄ / (λ̄ - 1) = V` and variance
`θ̄² / ((λ̄ - 1)² (λ̄ - 2)) = S²`. For each gene `g`, the iteration of `adjust` that starts at
`δ̂'² g` and alternates the two conditional posterior means
`γ = (n τ̄² γ̂' g + d γ̄) / (n τ̄² + d)` and
`d = (θ̄ + ∑ s ∈ batch i, (Z g s - γ) ^ 2 / 2) / (n / 2 + λ̄ - 1)`
converges to a limit `(γ*, δ*²)` with `δ*² > 0` that solves both equations. The estimate `γ*` is
a weighted average of `γ̂' g` and `γ̄` with weight less than `1` on `γ̂' g`: it shrinks the
gene-wise estimate towards the batch-wide mean. With `Z` the standardized data, these are the
estimates of `adjust` (`adjust_eq_of_standardized`).
