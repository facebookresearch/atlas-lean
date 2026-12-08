/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LinearBandit.LinUCB
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Stochastic linear bandit and LinUCB tests

* The history of round `t` lists the earlier rounds from round `1`.
* A stochastic linear bandit with `d = 1`, one round, the two actions `±1` and a Rademacher noise
  `±1`, for which the noise condition is `cosh α ≤ e^{α² / 2}`.
* A run of LinUCB with `d = 1`, one round, `λ = 1`, `β = 1`, the two actions `±1` and the
  confidence set `{1/2}`, to which the regret bound applies.
-/

namespace CSLibExtTest.MachineLearning.LinearBandit

open MeasureTheory Cslib.MachineLearning.LinearBandit
open scoped Matrix ENNReal

/-- The history of round `2` starts with the action and the reward of round `1`. -/
example {Ω : Type*} (A : ℕ → Ω → Fin 1 → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    (fun i : Fin (2 - 1) ↦ (A (i + 1) ω, X (i + 1) ω)) 0 = (A 1 ω, X 1 ω) := rfl

/-- The uniform law on `Bool`. -/
noncomputable def uniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure uniformBool := by
  constructor
  simp only [uniformBool, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem integral_uniformBool (f : Bool → ℝ) : ∫ ω, f ω ∂uniformBool = (f true + f false) / 2 := by
  rw [uniformBool, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

/-- The constant vector `1` of `ℝ^1`. -/
def e₁ : Fin 1 → ℝ := fun _ ↦ 1

/-- A stochastic linear bandit with `d = 1`, one round, `θ* = 1`, the action `1` among `±1`, and
the reward `1 ± 1`: the noise is `±1` with probability `1/2` each. -/
example : IsStochasticLinearBandit 1 e₁ (fun _ ↦ {e₁, -e₁}) uniformBool (fun _ _ ↦ e₁)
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
    · rw [hB, Measure.restrict_univ, integral_uniformBool, probReal_univ, mul_one]
      have := Real.cosh_le_exp_half_sq α
      rw [Real.cosh_eq] at this
      simpa [mul_neg] using this
    · simp [hB]

/-- A run of LinUCB with `d = 1`, one round, `λ = 1`, `β = 1`, the actions `±1` and the
confidence set `{1/2}`, inside the unit ball `E_1`: the action `1` has the larger upper confidence
bound. -/
theorem isLinUCB_one :
    IsLinUCB 1 (fun _ ↦ 1) (fun _ ↦ {e₁, -e₁}) (fun _ ↦ {fun _ ↦ 1 / 2}) 1 (fun _ ↦ e₁)
      (fun _ ↦ 0) := by
  intro t ht
  obtain rfl : t = 1 := by simpa using ht
  refine ⟨Set.singleton_nonempty _, ?_, Set.mem_insert _ _, ?_⟩
  · intro θ hθ
    obtain rfl := hθ
    simp only [LinUCB.ellipsoid, LinUCB.estimate, LinUCB.gram, Set.mem_ofPred_eq]
    norm_num [ellipticalGram, dotProduct, Matrix.mulVec]
  · intro b hb
    simp only [LinUCB.ucb, Set.image_singleton, csSup_singleton]
    rcases hb with rfl | rfl <;> norm_num [e₁, dotProduct]

/-- The regret bound applies to this run, with `θ* = 1/2`, which lies in the confidence set, and
`L = 1`. -/
example : ∑ _t ∈ Finset.Icc 1 1,
      (sSup ((fun b ↦ (fun _ ↦ 1 / 2 : Fin 1 → ℝ) ⬝ᵥ b) '' ({e₁, -e₁} : Set (Fin 1 → ℝ))) -
        (fun _ ↦ 1 / 2 : Fin 1 → ℝ) ⬝ᵥ e₁) ≤
    √(8 * (1 : ℕ) * 1 * Real.log ((LinUCB.gram 1 (fun _ ↦ e₁) 1).det /
      (LinUCB.gram 1 (fun _ ↦ e₁) 0).det)) := by
  refine (isLinUCB_one.regret_le le_rfl le_rfl one_pos zero_le_one ?_ ?_ le_rfl ?_ ?_).1
  · intro _ _ b hb b' hb'
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num [e₁, dotProduct]
  · intro _ _ b hb
    rcases hb with rfl | rfl <;> norm_num [e₁, dotProduct]
  · intro _ _ _ _ _
    exact le_rfl
  · intro t _
    rfl

end CSLibExtTest.MachineLearning.LinearBandit
