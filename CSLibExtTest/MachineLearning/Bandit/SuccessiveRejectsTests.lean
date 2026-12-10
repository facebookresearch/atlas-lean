/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SuccessiveRejects
import all CSLibExt.MachineLearning.Bandit.SuccessiveRejects

public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.Bandit.SuccessiveRejects

namespace CSLibExtTest.MachineLearning.Bandit.SuccessiveRejects

example : normalizer 2 = 1 := by norm_num [normalizer, sum_range_succ]

-- An odd budget gives equal per-arm counts after rounding up the quota.
example : phaseSize 2 5 1 = 2 := by
  apply (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr
  norm_num [normalizer, sum_range_succ]

-- With two arms only the one rejection phase is charged, also for tied observations.
example : pulls 5 (fun _ (_ : Fin 2) ↦ 0) 1 ≤ 5 := pulls_le (by decide) (by decide) _

-- Tied empirical means discard the least index, not both arms.
example : recommendation 5 (fun _ (_ : Fin 2) ↦ 0) = 1 := by
  suffices pick ((univ : Finset (Fin 2)).erase (pick univ)) = 1 by
    simpa [recommendation, survivors, reject, minima, score, Cslib.MachineLearning.UCB.empMean]
      using this
  decide

example (X : ℕ → Fin 3 → ℝ) : pulls 10 X 2 ≤ 10 := pulls_le (by decide) (by decide) _

-- Three arms with budget ten: the exact cumulative quotas are the ceilings of 7/4 and 21/8.
example : normalizer 3 = 4/3 := by norm_num [normalizer, sum_range_succ]

private theorem three_phase_one : phaseSize 3 10 1 = 2 := by
  apply (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr
  norm_num [normalizer, sum_range_succ]

/-- The second cumulative quota for three arms and a budget of ten pulls is three. -/
theorem three_phase_two : phaseSize 3 10 2 = 3 := by
  apply (Nat.ceil_eq_iff (by decide : 3 ≠ 0)).mpr
  norm_num [normalizer, sum_range_succ]

-- Three arms get the first two draws; two survivors get one more each.
example (X : ℕ → Fin 3 → ℝ) : pulls 10 X 2 = 8 := by
  have h := pulls_eq 10 X 2 (by decide)
  norm_num [sum_range_succ, three_phase_one, three_phase_two] at h
  exact h

-- At the threshold n=K every cumulative quota is zero; one arm is already the last survivor.
example : phaseSize 3 3 1 = 0 ∧ phaseSize 3 3 2 = 0 := by norm_num [phaseSize]
example (X : ℕ → Fin 1 → ℝ) : recommendation 4 X = 0 := Subsingleton.elim _ _

private noncomputable def twoArms : StochasticBandit 2 where
  law i := Measure.dirac (if i = 0 then (1 : ℝ) else 0)
  isProbabilityMeasure_law _ := inferInstance

private theorem mean_twoArms (i : Fin 2) : twoArms.mean i = (if i = 0 then 1 else 0) := by
  change (∫ x, x ∂Measure.dirac _) = _
  rw [integral_dirac]

private theorem support_twoArms (i : Fin 2) : ∀ᵐ x ∂twoArms.law i, x ∈ Set.Icc 0 1 := by
  change ∀ᵐ x ∂Measure.dirac (if i = 0 then (1:ℝ) else 0), x ∈ Set.Icc 0 1
  apply (ae_dirac_iff (p := fun x : ℝ ↦ x ∈ Set.Icc 0 1) measurableSet_Icc).2
  split <;> norm_num

private theorem best_twoArms : ∀ i ≠ (0 : Fin 2), twoArms.mean i < twoArms.mean 0 := by
  intro i hi
  simp [mean_twoArms, hi]

private theorem gapComplexity_twoArms : gapComplexity twoArms (Equiv.refl _) = 2 := by
  let f := fun i : Fin 2 ↦ (i.val + 1 : ℝ) / (twoArms.mean 0 - twoArms.mean i)^2
  change univ.sup' univ_nonempty f = 2
  apply le_antisymm
  · apply sup'_le
    intro i _
    fin_cases i <;> norm_num [f, mean_twoArms]
  · have he : f 1 = 2 := by norm_num [f, mean_twoArms]
    rw [← he]; exact le_sup' f (mem_univ (1 : Fin 2))

-- Theorem 2 gives a numerical error bound below one, not merely a theorem-name check.
example : (Cslib.MachineLearning.UCB.stackLaw twoArms).real {X | recommendation 6 X ≠ 0} ≤
    Real.exp (-2) := by
  have h := measureReal_error_le (K := 2) (n := 6) (by decide) (by decide)
    support_twoArms (Equiv.refl (Fin 2)) best_twoArms
  norm_num [gapComplexity_twoArms, normalizer, sum_range_succ] at h ⊢
  exact h

example : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

-- In the source convention the best arm receives the second arm's gap; the maximum is still two.
example : univ.sup' univ_nonempty (fun i : Fin 2 ↦ (i.val + 1 : ℝ) /
    (twoArms.mean 0 - twoArms.mean (if i = 0 then 1 else i)) ^ 2) = 2 := by
  simpa using (gapComplexity_eq_source (K := 2) le_rfl twoArms (Equiv.refl _)).symm.trans
    gapComplexity_twoArms

-- At the endpoint n=K the exponential bound is one for these two arms.
example : (Cslib.MachineLearning.UCB.stackLaw twoArms).real {X | recommendation 2 X ≠ 0} ≤ 1 := by
  refine (measureReal_error_le (K := 2) (n := 2) le_rfl le_rfl support_twoArms
    (Equiv.refl (Fin 2)) best_twoArms).trans_eq ?_
  norm_num

end CSLibExtTest.MachineLearning.Bandit.SuccessiveRejects
