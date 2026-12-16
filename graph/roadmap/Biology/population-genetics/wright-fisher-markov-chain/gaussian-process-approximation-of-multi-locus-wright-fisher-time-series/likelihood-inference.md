# Likelihood Inference

Two properties of `ℓ` on subsets of `admissible`:
- `θ` is a likelihood estimate on `A` exactly when `θ ∈ A` and `ℓ ζ ≤ ℓ θ` for every `ζ ∈ A`;
- for nested sets `A₀ ⊆ A₁` with likelihood estimates `θ₀`, `θ₁` of positive likelihood,
  `likelihoodRatioStatistic ℓ θ₀ θ₁ = 2 (log ℓ θ₁ - log ℓ θ₀)`, and it is nonnegative.
