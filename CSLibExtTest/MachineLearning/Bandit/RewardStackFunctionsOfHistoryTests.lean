/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.RewardStackFunctionsOfHistory

/-!
# Functions of the history in the reward-stack and canonical bandit models: tests

Instances of `map_rewardStackLaw_eq_map_canonicalLaw`: the pull count of an arm, the arm chosen
in the first round, the total reward and the event that an arm is never pulled have the same law
in the reward-stack model as under the canonical law, so the expected pull count and the
probability that an arm is never pulled are the same in the two models.
-/

namespace CSLibExtTest.MachineLearning.Bandit.RewardStackFunctionsOfHistory

open MeasureTheory Cslib.MachineLearning.Bandit

variable {k : ℕ} (ν : StochasticBandit k) (π : Policy k)

/-- The pull count of an arm has the same law in the two models. -/
example (n : ℕ) (i : Fin k) :
    (rewardStackLaw ν π n).map (fun p ↦ pullCount i p.2) =
      (canonicalLaw ν π n).map (pullCount i) :=
  congrArg Subtype.val ((map_rewardStackLaw_eq_map_canonicalLaw.{0} ν π n).2 i)

/-- The arm chosen in the first round has the same law in the two models. -/
example (n : ℕ) :
    (rewardStackLaw ν π (n + 1)).map (fun p ↦ (p.2 0).1) =
      (canonicalLaw ν π (n + 1)).map (fun h ↦ (h 0).1) :=
  congrArg Subtype.val ((map_rewardStackLaw_eq_map_canonicalLaw.{0} ν π (n + 1)).1 (Fin k) _
    (measurable_fst.comp (measurable_pi_apply 0)))

/-- The total reward has the same law in the two models. -/
example (n : ℕ) :
    (rewardStackLaw ν π n).map (fun p ↦ ∑ t, (p.2 t).2) =
      (canonicalLaw ν π n).map (fun h ↦ ∑ t, (h t).2) :=
  congrArg Subtype.val ((map_rewardStackLaw_eq_map_canonicalLaw.{0} ν π n).1 ℝ _
    (Finset.measurable_sum _ fun t _ ↦ measurable_snd.comp (measurable_pi_apply t)))

/-- The probability that arm `i` is never pulled is the same in the two models. -/
example (n : ℕ) (i : Fin k) :
    rewardStackLaw ν π n {p | pullCount i p.2 = 0} =
      canonicalLaw ν π n {h | pullCount i h = 0} := by
  have h := congrArg (fun μ : Measure ℕ ↦ μ {0})
    (congrArg Subtype.val ((map_rewardStackLaw_eq_map_canonicalLaw.{0} ν π n).2 i))
  have hm : Measurable fun p : (ℕ → Fin k → ℝ) × History k n ↦ pullCount i p.2 :=
    (measurable_pullCount i).comp measurable_snd
  change (rewardStackLaw ν π n).map (fun p ↦ pullCount i p.2) {0} =
    (canonicalLaw ν π n).map (pullCount i) {0} at h
  rw [Measure.map_apply hm (measurableSet_singleton 0),
    Measure.map_apply (measurable_pullCount i) (measurableSet_singleton 0)] at h
  exact h

/-- The expected pull count of an arm is the same in the two models. -/
example (n : ℕ) (i : Fin k) :
    ∫ p, (pullCount i p.2 : ℝ) ∂rewardStackLaw ν π n =
      ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n := by
  have hm : Measurable fun h : History k n ↦ (pullCount i h : ℝ) :=
    (measurable_of_countable Nat.cast).comp (measurable_pullCount i)
  calc ∫ p, (pullCount i p.2 : ℝ) ∂rewardStackLaw ν π n
      = ∫ x, x ∂(rewardStackLaw ν π n).map (fun p ↦ (pullCount i p.2 : ℝ)) :=
        (integral_map (hm.comp measurable_snd).aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, x ∂(canonicalLaw ν π n).map (fun h ↦ (pullCount i h : ℝ)) := by
        rw [map_rewardStackLaw_comp_snd ν π hm]
    _ = ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n :=
        integral_map hm.aemeasurable aestronglyMeasurable_id

end CSLibExtTest.MachineLearning.Bandit.RewardStackFunctionsOfHistory
