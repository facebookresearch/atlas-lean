/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.CausalIdentification
public import Mathlib.Probability.Distributions.Uniform

/-!
# The generalized Oaxaca–Blinder imputation estimator

The arms of a treated set, the imputed potential outcomes, the generalized Oaxaca–Blinder
estimator of equation (1) of Cohen and Fogarty, mean-centered affine predictions, the allocation
fractions, the empirical error process, and the uniform assignment law of complete
randomization.

## References

* K. Guo and G. Basse, "The generalized Oaxaca–Blinder estimator", Journal of the American
  Statistical Association (2023), https://doi.org/10.1080/01621459.2021.1941053.
* P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
  estimators", Biometrika (2024), https://doi.org/10.1093/biomet/asad036, equation (1).
-/

@[expose] public section

namespace MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder

open MathlibExt.Probability.Causality MeasureTheory Finset

local instance assignmentSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤

/-- **Treatment arm.** Arm `1` is the treated set; arm `0` is its complement. -/
def arm {N : ℕ} (S : Finset (Fin N)) (z : Fin 2) : Finset (Fin N) :=
  if z = 1 then S else Sᶜ

/-- **Imputed potential outcome.** Retain an observed outcome and predict a missing potential
outcome. -/
noncomputable def imputedOutcome {N k : ℕ} (y : Fin 2 → Fin N → ℝ)
    (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (S : Finset (Fin N)) (z : Fin 2) (i : Fin N) : ℝ :=
  if i ∈ arm S z then y z i else μ z (x i)

/-- **Generalized Oaxaca–Blinder estimator.** `N⁻¹ ∑ᵢ (ŷᵢ(1) - ŷᵢ(0))`, where
`ŷᵢ(z) = imputedOutcome y x μ S z i` (equation (1)). -/
noncomputable def generalizedOaxacaBlinder {N k : ℕ} (y : Fin 2 → Fin N → ℝ)
    (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  ate (imputedOutcome y x μ S 0) (imputedOutcome y x μ S 1)

/-- **Mean-centered affine predictions.** Affine arm-specific predictions with covariates
centered at the population mean. -/
noncomputable def centeredAffine {N k : ℕ} (x : Fin N → Fin k → ℝ)
    (α : Fin 2 → ℝ) (β : Fin 2 → Fin k → ℝ)
    (z : Fin 2) (v : Fin k → ℝ) : ℝ :=
  α z + ∑ j, β z j * (v j - popMean (fun i => x i j))

/-- **Allocation fraction of an arm.** `n₁ / N` for arm `1` and `(N - n₁) / N` for arm `0`. -/
noncomputable def allocation (N n₁ : ℕ) (z : Fin 2) : ℝ :=
  (if z = 1 then (n₁ : ℝ) else ((N - n₁ : ℕ) : ℝ)) / N

/-- **Empirical error process.** Under complete randomization,
`N^{-1/2} ∑_i f(i) (𝟙(i ∈ arm z) / allocation z - 1)`. -/
noncomputable def errorProcess {N : ℕ} (n₁ : ℕ) (S : Finset (Fin N))
    (z : Fin 2) (f : Fin N → ℝ) : ℝ :=
  (∑ i, f i * ((if i ∈ arm S z then (1 : ℝ) else 0) / allocation N n₁ z - 1)) /
    Real.sqrt N

/-- **Uniform assignment law.** The uniform assignment law on treated sets of the specified
size. -/
noncomputable def assignmentLaw (N n₁ : ℕ) : Measure (Finset (Fin N)) :=
  Measure.uniformOfFinset ((univ : Finset (Fin N)).powersetCard n₁)

/-- **The uniform assignment law is a probability measure** when `n₁ ≤ N`. -/
theorem assignmentLaw_probability (N n₁ : ℕ) (h : n₁ ≤ N) :
    IsProbabilityMeasure (assignmentLaw N n₁) := by
  constructor
  rw [assignmentLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  apply ENNReal.div_self
  · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ne_zero]
    exact (Nat.choose_pos h).ne'
  · simp

end MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
