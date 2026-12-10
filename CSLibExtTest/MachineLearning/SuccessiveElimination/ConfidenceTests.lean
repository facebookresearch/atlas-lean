/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.Confidence

/-!
# Confidence event of successive elimination: tests

* The confidence radius after no sample is `0`; for one arm, `δ = 1/5` and one sample its square
  is `log 25`.
* With no arm, the confidence event holds at all stacks.
* Point masses at numbers in `[0, 1]` give bandits with rewards in `[0, 1]`, so the hypotheses of
  `one_sub_le_measureReal_good` are satisfiable; for two such arms and `δ = 1/10` the event has
  probability at least `9/10`.
* For such a bandit and `0 < δ < 1`, the event holds at the stacks whose entries all equal the
  means, so it is not empty.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

open MeasureTheory ProbabilityTheory Real
open Cslib.MachineLearning Cslib.MachineLearning.Bandit Cslib.MachineLearning.SuccessiveElimination

variable {k : ℕ}

/-! ## The radius -/

/-- The confidence radius after no sample is `0`. -/
example (k : ℕ) (δ : ℝ) : radius k δ 0 = 0 := by
  simp [radius]

/-- For one arm, `δ = 1/5` and one sample, the square of the radius is `log 25`. -/
example : radius 1 (1 / 5) 1 ^ 2 = Real.log 25 := by
  rw [radius, Real.sq_sqrt]
  · norm_num
  · have h : (0 : ℝ) ≤ Real.log 25 := Real.log_nonneg (by norm_num)
    norm_num
    linarith

/-! ## The event -/

/-- With no arm, the confidence event holds at all stacks. -/
example (ν : StochasticBandit 0) (δ : ℝ) (x : ℕ → Fin 0 → ℝ) : good ν δ x :=
  fun _ _ i ↦ i.elim0

/-- The bandit whose arm `i` always gives the reward `c i`. -/
noncomputable def diracBandit (c : Fin k → ℝ) : StochasticBandit k :=
  ⟨fun i ↦ Measure.dirac (c i), fun _ ↦ inferInstance⟩

theorem mean_diracBandit (c : Fin k → ℝ) (i : Fin k) : (diracBandit c).mean i = c i := by
  simp [StochasticBandit.mean, diracBandit]

/-- Point masses at numbers in `[0, 1]` give rewards in `[0, 1]`. -/
theorem ae_mem_Icc_diracBandit (c : Fin k → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    ∀ᵐ r ∂(diracBandit c).law i, r ∈ Set.Icc (0 : ℝ) 1 :=
  (ae_dirac_iff measurableSet_Icc).2 (hc i)

/-- For two arms with deterministic rewards `1` and `0` and `δ = 1/10`, the confidence event has
probability at least `9/10`. -/
example : 9 / 10 ≤ (UCB.stackLaw (diracBandit ![(1 : ℝ), 0])).real
    {x | good (diracBandit ![(1 : ℝ), 0]) (1 / 10) x} := by
  have h := one_sub_le_measureReal_good (ν := diracBandit ![(1 : ℝ), 0])
    (ae_mem_Icc_diracBandit _ fun i ↦ by fin_cases i <;> simp) (δ := 1 / 10) (by norm_num)
  linarith

/-- For deterministic rewards and `0 < δ < 1`, the confidence event holds at the stacks whose
entries all equal the means. -/
example (c : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    good (diracBandit c) δ (fun _ i ↦ c i) := by
  intro s hs i
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  simp only [UCB.empMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mean_diracBandit]
  rw [mul_div_cancel_left₀ _ (by positivity), sub_self, abs_zero, radius]
  refine Real.sqrt_pos.2 (div_pos (Real.log_pos ?_) (by positivity))
  rw [lt_div_iff₀ hδ]
  nlinarith

end CSLibExtTest.MachineLearning.SuccessiveElimination
