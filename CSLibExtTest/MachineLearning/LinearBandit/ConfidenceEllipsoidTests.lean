/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LinearBandit.ConfidenceEllipsoid
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Self-normalized bound and confidence ellipsoid tests

* The self-normalized bound for one Rademacher step `η_1 = ±1` on `Bool`, with `d = 1`, `X_t = 1`,
  `V = 1`, `R = 1` and the filtration that knows nothing at time `0` and everything afterwards; the
  noise condition at time `1` is `cosh λ ≤ e^{λ² / 2}`.
* The confidence ellipsoid for the stochastic linear bandit with `d = 1`, one round, `θ* = 1`, the
  action `1` and the reward `1 ± 1`, with `λ = 1` and `δ = 1/2`.
-/

namespace CSLibExtTest.MachineLearning.LinearBandit.ConfidenceEllipsoidTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.LinearBandit
open scoped Matrix ENNReal

/-- A fair coin: the uniform law on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

/-- The mean of `e^{λ η}` for a Rademacher sign `η = ±1` is `cosh λ ≤ e^{λ² / 2}`. -/
theorem integral_exp_sign_le (l : ℝ) :
    ∫ ω, Real.exp (l * if ω then 1 else -1) ∂coin ≤ Real.exp (l ^ 2 / 2) := by
  rw [integral_coin]
  have := Real.cosh_le_exp_half_sq l
  rw [Real.cosh_eq] at this
  simpa [mul_neg] using this

/-! ### The self-normalized bound -/

/-- The filtration on `Bool` that knows nothing at time `0` and everything afterwards. -/
noncomputable def revealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact bot_le
    · have hj : j ≠ 0 := by omega
      simp only [hi, hj, ite_false, le_refl]
  le' t := by
    by_cases ht : t = 0
    · simp only [ht, ite_true]
      exact bot_le
    · simp only [ht, ite_false, le_refl]

/-- One Rademacher step: `η_1 = ±1`, and `η_t = 0` at the other times. -/
noncomputable def signNoise (t : ℕ) (ω : Bool) : ℝ :=
  if t = 1 then (if ω then 1 else -1) else 0

/-- The constant vector `1` of `ℝ^1`. -/
def e₁ : Fin 1 → ℝ := fun _ ↦ 1

/-- The self-normalized bound applies to one Rademacher step with the vectors `X_t = 1`. -/
example {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ coin.real {ω | ∀ t, (∑ s ∈ Finset.Icc 1 t, signNoise s ω • e₁) ⬝ᵥ
        ((ellipticalGram 1 (fun _ ↦ e₁) t)⁻¹ *ᵥ ∑ s ∈ Finset.Icc 1 t, signNoise s ω • e₁) ≤
      2 * 1 ^ 2 * Real.log (√(ellipticalGram 1 (fun _ ↦ e₁) t).det *
        (√(1 : Matrix (Fin 1) (Fin 1) ℝ).det)⁻¹ / δ)} := by
  refine self_normalized_bound (X := fun _ _ ↦ e₁) revealFiltration zero_le_one
    Matrix.PosDef.one (fun t ↦ ?_) (fun _ ↦ measurable_const) (fun t l ↦ ?_) hδ
  · have h : revealFiltration (t + 1) = (inferInstance : MeasurableSpace Bool) := by
      simp [revealFiltration]
    rw [h]
    exact measurable_of_countable _
  · refine ⟨Integrable.of_finite, ?_⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · -- At time `1`, the conditional expectation given the trivial σ-algebra is the mean.
      have h : revealFiltration 0 = ⊥ := by simp [revealFiltration]
      rw [h, condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      simpa [signNoise] using integral_exp_sign_le l
    · -- Later, the noise vanishes.
      have h : (fun ω ↦ Real.exp (l * signNoise (t + 1) ω)) = fun _ ↦ 1 := by
        funext ω
        simp [signNoise, ht.ne']
      rw [h, condExp_const (revealFiltration.le t)]
      exact ae_of_all _ fun _ ↦ Real.one_le_exp (by positivity)

/-! ### The confidence ellipsoid -/

/-- A stochastic linear bandit with `d = 1`, one round, `θ* = 1`, the action `1` among `±1`, and
the reward `1 ± 1`: the noise is `±1` with probability `1/2` each. -/
theorem isStochasticLinearBandit_coin :
    IsStochasticLinearBandit 1 e₁ (fun _ ↦ {e₁, -e₁}) coin (fun _ _ ↦ e₁)
      (fun _ ω ↦ 1 + if ω then 1 else -1) where
  isProbabilityMeasure := inferInstance
  measurable_action _ _ := measurable_const
  measurable_reward _ _ := measurable_of_countable _
  mem_action _ _ _ := Set.mem_insert _ _
  integrable_exp _ _ _ := Integrable.of_finite
  setIntegral_exp_le t ht α S _ := by
    obtain rfl : t = 1 := by simpa using ht
    have hη : ∀ ω : Bool, (1 + if ω then 1 else -1) - e₁ ⬝ᵥ e₁ = if ω then (1 : ℝ) else -1 := by
      intro ω
      simp [e₁, dotProduct]
    simp only [hη]
    set B :=
      (fun ω : Bool ↦ ((fun i : Fin (1 - 1) ↦ (e₁, (1 : ℝ) + if ω then 1 else -1)), e₁)) ⁻¹' S
    have hB : B = Set.univ ∨ B = ∅ := by
      have hc : (fun ω : Bool ↦ ((fun i : Fin (1 - 1) ↦ (e₁, (1 : ℝ) + if ω then 1 else -1)), e₁)) =
          fun _ ↦ ((fun i : Fin 0 ↦ i.elim0), e₁) := by
        funext ω
        refine Prod.ext ?_ rfl
        funext i
        exact i.elim0
      simp only [B, hc]
      by_cases h : ((fun i : Fin 0 ↦ i.elim0), e₁) ∈ S
      · exact Or.inl (Set.eq_univ_of_forall fun _ ↦ h)
      · exact Or.inr (Set.eq_empty_of_forall_notMem fun _ ↦ h)
    rcases hB with hB | hB
    · rw [hB, Measure.restrict_univ, probReal_univ, mul_one]
      exact integral_exp_sign_le α
    · simp [hB]

/-- The confidence ellipsoid for this bandit, with `λ = 1` and `δ = 1/2`. -/
example : 1 - 1 / 2 ≤ coin.real {ω | ∀ t ≤ 1,
      √((LinUCB.estimate 1 (fun _ ↦ e₁) (fun _ ↦ 1 + if ω then 1 else -1) t - e₁) ⬝ᵥ
          (LinUCB.gram 1 (fun _ ↦ e₁) t *ᵥ
            (LinUCB.estimate 1 (fun _ ↦ e₁) (fun _ ↦ 1 + if ω then 1 else -1) t - e₁))) <
        √1 * √(e₁ ⬝ᵥ e₁) +
          √(2 * Real.log (1 / (1 / 2)) +
            Real.log ((LinUCB.gram 1 (fun _ ↦ e₁) t).det / 1 ^ 1))} :=
  isStochasticLinearBandit_coin.confidence_ellipsoid one_pos (by norm_num)

end CSLibExtTest.MachineLearning.LinearBandit.ConfidenceEllipsoidTests
