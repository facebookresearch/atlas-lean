/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.AdaptiveTreatmentEffect

/-! # Tests for the running average treatment effect under adaptive randomization -/

open MathlibExt.Probability MathlibExt.Probability.Statistics

-- A treated unit: the centred score is its outcome residual over the propensity.
example (e ŷ₀ ŷ₁ : Unit → ℝ) (y₀ y₁ : ℝ) :
    Causality.aipwScore Set.univ id (Causality.observed Set.univ (fun _ => y₀) (fun _ => y₁))
        e ŷ₀ ŷ₁ () - (ŷ₁ () - ŷ₀ ()) = (y₁ - ŷ₁ ()) / e () := by
  rw [aipwScore_id_observed_sub]
  simp

-- A control unit: the centred score is minus its outcome residual over one minus the propensity.
example (e ŷ₀ ŷ₁ : Unit → ℝ) (y₀ y₁ : ℝ) :
    Causality.aipwScore ∅ id (Causality.observed ∅ (fun _ => y₀) (fun _ => y₁))
        e ŷ₀ ŷ₁ () - (ŷ₁ () - ŷ₀ ()) = -((y₀ - ŷ₀ ()) / (1 - e ())) := by
  rw [aipwScore_id_observed_sub]
  simp

-- The deviation bound `1 / ε` is attained by a treated unit with propensity `ε` and residual `1`.
example {ε : ℝ} (hε : 0 < ε) :
    |Causality.aipwScore Set.univ id (fun _ : Unit => (1 : ℝ)) (fun _ => ε) (fun _ => 0)
        (fun _ => 0) () - (0 - 0)| = 1 / ε := by
  simp [Causality.aipwScore_of_mem (Set.mem_univ ()), abs_of_pos hε]

/--
info: 'MathlibExt.Probability.Statistics.aipwScore_id_observed_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms aipwScore_id_observed_sub

/--
info: 'MathlibExt.Probability.Statistics.abs_aipwScore_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_aipwScore_sub_le

/--
info: 'MathlibExt.Probability.Statistics.measurable_aipwScore_id_observed_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_aipwScore_id_observed_sub

/--
info: 'MathlibExt.Probability.Statistics.condExp_aipwScore_id_observed_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms condExp_aipwScore_id_observed_sub

/--
info: 'MathlibExt.Probability.Statistics.runningATE_confidenceSequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runningATE_confidenceSequence

-- The running-ATE sequence with the linear boundary at `pmin = 1/2` (constant propensity `1/2`):
-- scale `2 / (1/2) = 4`, tilt `1/8`, total error `δ`.
open MeasureTheory in
example {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {T : ℕ → Set Ω} {Ŷ₀ Ŷ₁ : ℕ → Ω → ℝ} {Y₀ Y₁ : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hT : ∀ i, MeasurableSet[ℱ (i + 1)] (T i))
    (hPT : ∀ i, (fun _ : Ω => (1 / 2 : ℝ)) =ᵐ[μ] μ[(T i).indicator 1 | ℱ i])
    (hY₀ : ∀ i, Y₀ i ∈ Set.Icc (0 : ℝ) 1) (hY₁ : ∀ i, Y₁ i ∈ Set.Icc (0 : ℝ) 1)
    (hŶ₀ : ∀ i, StronglyMeasurable[ℱ i] (Ŷ₀ i)) (hŶ₁ : ∀ i, StronglyMeasurable[ℱ i] (Ŷ₁ i))
    (hŶ₀b : ∀ i, ∀ᵐ ω ∂μ, Ŷ₀ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hŶ₁b : ∀ i, ∀ᵐ ω ∂μ, Ŷ₁ i ω ∈ Set.Icc (0 : ℝ) 1) :
    1 - 2 * (δ / 2) ≤ μ.real {ω | ∀ t : ℕ, 0 < t →
      |(∑ i ∈ Finset.range t, Causality.aipwScore (T i) id
            (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (fun _ => (1 / 2 : ℝ))
            (Ŷ₀ i) (Ŷ₁ i) ω) / (t : ℝ) - (∑ i ∈ Finset.range t, (Y₁ i - Y₀ i)) / (t : ℝ)| <
        ((Real.log (1 / (δ / 2)) + empiricalBernsteinPsi (2 / (1 / 2)) (1 / 8) *
          (∑ i ∈ Finset.range t, (Causality.aipwScore (T i) id
            (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (fun _ => (1 / 2 : ℝ))
            (Ŷ₀ i) (Ŷ₁ i) ω - (Ŷ₁ i ω - Ŷ₀ i ω)) ^ 2)) / (1 / 8)) / (t : ℝ)} :=
  runningATE_confidenceSequence (P := fun _ _ => (1 / 2 : ℝ)) (pmin := 1 / 2) (α := δ / 2)
    (u := fun v => (Real.log (1 / (δ / 2)) + empiricalBernsteinPsi (2 / (1 / 2)) (1 / 8) * v) /
      (1 / 8))
    (by norm_num) hT (fun _ => stronglyMeasurable_const) hPT
    (fun _ => Filter.Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩)
    hY₀ hY₁ hŶ₀ hŶ₁ hŶ₀b hŶ₁b
    (isSubExponentialBoundary_linear (c := 2 / (1 / 2)) (l := 1 / 8) (α := δ / 2)
      (by norm_num) (by norm_num) (half_pos hδ))
