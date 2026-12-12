/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.IndexTails

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Tests for the tail bounds of the horizon index

* The horizon bonus vanishes at the count $0$, at the count $T$ and at every count above $T$,
  and equals the bonus of UCB(δ) at $\delta = s / T$.
* The weighted tail sum has a uniform bound at unit tolerance.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison

open MeasureTheory ProbabilityTheory Finset Real
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.GaussianCommitComparison

/-! ## The horizon bonus at the boundary counts -/

/-- The horizon bonus at the count `0` is `0`. -/
example (T : ℕ) : horizonBonus T 0 = 0 := by
  simp [horizonBonus]

/-- The horizon bonus at the count `T` is `0`. -/
theorem horizonBonus_at_horizon (T : ℕ) : horizonBonus T T = 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [horizonBonus]
  · have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [horizonBonus, div_self hT']

/-- The horizon bonus at a count above the horizon is `0`. -/
example {T s : ℕ} (h : T < s) : horizonBonus T s = 0 := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (Nat.zero_le T).trans_lt h
  have hlt : (T : ℝ) / s < 1 := (div_lt_one hs).2 (by exact_mod_cast h)
  have hlog : Real.log ((T : ℝ) / s) ≤ 0 :=
    Real.log_nonpos (div_nonneg (Nat.cast_nonneg _) hs.le) hlt.le
  rw [horizonBonus, Real.sqrt_eq_zero']
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le

/-- The horizon bonus is the bonus of UCB(δ) at `δ = s / T`. -/
example : horizonBonus 4 1 = Cslib.MachineLearning.UCB.bonus (1 / 4) 1 := by
  simpa using horizonBonus_eq_bonus 4 1

/-- The uniform bound on the tail sums, at `ε = 1`. -/
example : ∃ C : ℝ, ∀ T : ℕ, ∑ s ∈ Icc 1 T,
    (Real.exp (-(s : ℝ) * 1 ^ 2 / 2) + (s : ℝ) * Real.exp (-(s : ℝ) * 1 ^ 2 / 2)) ≤ C :=
  sum_exp_tails_bounded one_pos

-- A strictly interior bonus: the count, horizon and both sides of the square identity are nonzero.
example : 0 ≤ horizonBonus 4 2 := horizonBonus_nonneg 4 2

example : 2 * horizonBonus 4 2 ^ 2 = 2 * Real.log 2 := by
  convert mul_horizonBonus_sq (T := 4) (s := 2) (by decide) (by decide) using 1
  norm_num

-- The two fixed-count estimates below use Gaussian rewards with means one and zero.
private noncomputable def twoArms : StochasticBandit 2 where
  law j := gaussianReal (![1, 0] j) 1
  isProbabilityMeasure_law _ := inferInstance

private theorem mean_twoArms (j : Fin 2) : twoArms.mean j = ![(1 : ℝ), 0] j :=
  integral_id_gaussianReal

private theorem centered_twoArms (j : Fin 2) :
    HasSubgaussianMGF (fun r ↦ r - twoArms.mean j) 1 (twoArms.law j) := by
  rw [mean_twoArms]
  change HasSubgaussianMGF (fun y : ℝ ↦ y - ![1, 0] j) 1 (gaussianReal (![1, 0] j) 1)
  apply (HasSubgaussianMGF.id_map_iff (X := fun y : ℝ ↦ y - ![1, 0] j)
    (measurable_id.sub_const _).aemeasurable).mp
  rw [gaussianReal_map_sub_const, sub_self]
  exact ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by simp [mgf_id_gaussianReal]⟩

example : (Cslib.MachineLearning.UCB.stackLaw twoArms).real {X |
    2 ≤ Cslib.MachineLearning.UCB.empMean (fun r ↦ X r 0) 2} ≤ Real.exp (-1) := by
  have h := measureReal_empMean_ge centered_twoArms (0 : Fin 2)
    (ε := 1) (s := 2) (by norm_num) (by decide)
  norm_num [mean_twoArms] at h ⊢
  exact h

example : 4 * (Cslib.MachineLearning.UCB.stackLaw twoArms).real {X |
    Cslib.MachineLearning.UCB.empMean (fun r ↦ X r 0) 2 + horizonBonus 4 2 ≤ 0} ≤
      2 * Real.exp (-1) := by
  have h := measureReal_empMean_add_bonus_le centered_twoArms
    (0 : Fin 2) (ε := 1) (T := 4) (s := 2) (by norm_num) (by decide) (by decide)
  norm_num [mean_twoArms] at h ⊢
  exact h

end CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison
