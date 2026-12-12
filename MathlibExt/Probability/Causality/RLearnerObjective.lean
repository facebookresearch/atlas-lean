/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.AugmentedIPW.CrossFitting
public import Mathlib.Order.Filter.Extr

/-!
# The empirical objective of the R-learner

This is the finite-sample objective in Nie and Wager, *Quasi-oracle estimation of heterogeneous
treatment effects*, Biometrika (2021), eq. 4. <https://doi.org/10.1093/biomet/asaa076>
-/

@[expose] public section

open MathlibExt.Probability.Causality.AugmentedIPW.CrossFitting (crossFitEstimator trainFold)

namespace MathlibExt.Probability.Causality

/-- The empirical **R-learner objective** at `τ` (Nie and Wager, eq. 4). Each observation is a
triple `(X, Y, W)` with binary `W`. Each nuisance fitter sees only the training data outside
that observation's fold; it is evaluated at the observation's covariate. The objective adds
`penalty τ` to the mean of `(Y - m̂(X) - (W - ê(X)) τ(X))²`, coding `W` as `0` or `1`.

The sample average totalizes to `0` at `n = 0`. -/
noncomputable def rLearnerObjective {Ω 𝒳 : Type*} {K : ℕ} (sample : ℕ → Ω → 𝒳 × ℝ × Bool)
    (fold : ℕ → ℕ → Fin K) (n : ℕ)
    (fitM fitE : (k : Fin K) → (trainFold fold n k → 𝒳 × ℝ × Bool) → 𝒳 → ℝ)
    (penalty : (𝒳 → ℝ) → ℝ) (τ : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  -- The aggregator accepts a score at every sample size, but only queries it at `n`.
  crossFitEstimator sample fold (fun N k (training, x, y, w) =>
    if h : N = n then
      let data : trainFold fold n k → 𝒳 × ℝ × Bool := h ▸ training
      (y - fitM k data x - ((if w then 1 else 0) - fitE k data x) * τ x) ^ 2
    else 0) n ω + penalty τ

/-- The empirical **R-learner argmin set** (Nie and Wager, eq. 4): candidate functions whose
regularized cross-fitted objective is no larger than that of any other candidate. This set may
be empty or contain multiple functions; no selection, attainment or statistical guarantee is
asserted. -/
def rLearnerMinimizers {Ω 𝒳 : Type*} {K : ℕ} (sample : ℕ → Ω → 𝒳 × ℝ × Bool)
    (fold : ℕ → ℕ → Fin K) (n : ℕ)
    (fitM fitE : (k : Fin K) → (trainFold fold n k → 𝒳 × ℝ × Bool) → 𝒳 → ℝ)
    (penalty : (𝒳 → ℝ) → ℝ) (candidates : Set (𝒳 → ℝ)) (ω : Ω) : Set (𝒳 → ℝ) :=
  {τ ∈ candidates | IsMinOn (fun t => rLearnerObjective sample fold n fitM fitE penalty t ω)
    candidates τ}

end MathlibExt.Probability.Causality
