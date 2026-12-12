# ComBat's adjusted data in terms of the standardized data

Let `α̂`, `β̂` and `σ̂` be the
standardization's estimates for `Y` (as in `adjust` and `leastSquares_standardization`), and `Z`
the standardized data, `Z h t = (Y h t - α̂ h - ∑ k, x t k * β̂ h k) / σ̂ h`. Then

`adjust batch x Y g s = σ̂ g / √δ*² * (Z g s - γ*) + α̂ g + ∑ k, x s k * β̂ g k`,

where `δ*²` and `γ*` are the empirical Bayes estimates of `empiricalBayes_fixedPoint` for `Z`, the
batch `batch s` of the sample and the gene `g`, written with the same expressions: that theorem
describes the estimates that `adjust` uses. In particular, when the gene-wise variances of the
batch have positive variance `S²` over the genes, `δ*² > 0` and
`δ*² = (θ̄ + ∑ t ∈ batch s, (Z g t - γ*) ^ 2 / 2) / (n / 2 + λ̄ - 1)`, with
`γ* = (n τ̄² γ̂' g + δ*² γ̄) / (n τ̄² + δ*²)`.
