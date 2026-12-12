/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.RewardConditionalMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the conditional mean of a transition reward given the states

A chain on two states that moves from either state to state `1`. The transition out of state `0`
pays `0` or `2` with probability `1/2` each, and the transition out of state `1` pays `1`. Over
one transition from state `0`, the reward has the mean `1` of its transition.
-/

namespace MathlibExtTest.Probability.MarkovChain.RewardConditionalMean

open MeasureTheory MathlibExt.Probability.MarkovChain.RewardPathLaw
  MathlibExt.Probability.MarkovChain.RewardConditionalMean
open scoped ENNReal

noncomputable section

-- The transition matrix: both states move to state `1`.
def P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 1]

-- The reward laws: `0` or `2` with probability `1/2` out of state `0`, `1` out of state `1`.
def q : Fin 2 → Fin 2 → Measure ℝ := fun _ j =>
  if j = 0 then (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 2) else Measure.dirac 1

instance (i j : Fin 2) : IsProbabilityMeasure (q i j) := by
  unfold q
  split_ifs
  · constructor
    simp [← mul_two, ENNReal.inv_mul_cancel]
  · infer_instance

theorem P_nonneg (i j : Fin 2) : 0 ≤ P i j := by
  fin_cases i <;> fin_cases j <;> norm_num [P]

theorem q_int (i j : Fin 2) : Integrable (fun r : ℝ => r) (q i j) := by
  unfold q
  split_ifs
  · exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)) |>.smul_measure
      (by simp)
  · exact integrable_dirac (by simp)

theorem mean_q (i : Fin 2) : ∫ r, r ∂q i 0 = 1 := by
  simp only [q, ite_true]
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp))]
  simp

-- The mean of the first reward from state `0` is the mean `1` of its transition.
example : ∫ z, z.2 0 ∂pathLaw P q 1 0 = 1 := by
  have h := integral_mul_reward_pathLaw (P := P) (q := q) P_nonneg q_int 1 0 0 fun _ => 1
  simp only [one_mul] at h
  rw [h]
  have hst : ∀ᵐ z ∂pathLaw P q 1 0, z.1 (0 : Fin 1).castSucc = 0 := ae_pathLaw_state_zero 1 0
  rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hst.mono fun z hz => by simp only [hz, mean_q])]
  have := isProbabilityMeasure_pathLaw (q := q) P_nonneg (fun j => by
    fin_cases j <;> simp [P, Fin.sum_univ_two]) 1 0
  simp

end

end MathlibExtTest.Probability.MarkovChain.RewardConditionalMean
