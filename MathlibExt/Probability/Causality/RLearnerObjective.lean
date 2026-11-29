/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.AugmentedIPW.CrossFitting

/-!
# The empirical objective of the R-learner

This is the finite-sample objective in Nie and Wager, *Quasi-oracle estimation of heterogeneous
treatment effects*, Biometrika (2021), eq. 4. <https://doi.org/10.1093/biomet/asaa076>
-/

@[expose] public section

open MathlibExt.Probability.Causality.AugmentedIPW.CrossFitting (trainData trainFold)

namespace MathlibExt.Probability.Causality

/-- The empirical **R-learner objective** at `τ` (Nie and Wager, eq. 4). Each observation is a
triple `(X, Y, W)` with binary `W`. Each nuisance fitter sees only the training data outside
that observation's fold; it is evaluated at the observation's covariate. The objective adds
`penalty τ` to the mean of `(Y - m̂(X) - (1_W - ê(X)) τ(X))²`.

The estimator, when attained, is a minimizer over the chosen candidate class. The objective
asserts neither existence of a minimizer nor any statistical guarantee. The sample average
totalizes to `0` at `n = 0`. -/
noncomputable def rLearnerObjective {Ω 𝒳 : Type*} {K : ℕ} (sample : ℕ → Ω → 𝒳 × ℝ × Bool)
    (fold : ℕ → ℕ → Fin K) (n : ℕ)
    (fitM fitE : (k : Fin K) → (trainFold fold n k → 𝒳 × ℝ × Bool) → 𝒳 → ℝ)
    (penalty : (𝒳 → ℝ) → ℝ) (τ : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n,
    let k := fold n i
    let training := trainData sample fold n k ω
    let (x, y, w) := sample i ω
    (y - fitM k training x - ((if w then 1 else 0) - fitE k training x) * τ x) ^ 2) + penalty τ

end MathlibExt.Probability.Causality
