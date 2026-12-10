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
