/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ETC.Regret
import CSLibExtTest.MachineLearning.ETC.ConcentrationTests
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regret of explore-then-commit: tests

The tests apply both regret bounds to two Gaussian arms with means `0` and `1` and variance `1`,
which are `1`-subgaussian (the Gaussian fixtures of `ConcentrationTests`). The second arm is
optimal, so the gaps are `Δ_0 = 1` and `Δ_1 = 0`.

* Theorem 6.1 (`regret_etc_le`) with `k = 2` arms, `m = 2` explorations of each arm and horizon
  `n = 8`: `R_8 ≤ 2 + 4 exp (-1/2)`, which is below `6`, and below `n Δ_0 = 8`.
* The tuned two-armed bound (`regret_etc_two_le`) with the budget `tunedBudget n 1`: the regret
  is at most `min (n, 1 + 4 (1 + max (0, log (n / 4))))`; at the horizon `64` this is at most
  `17`, below `n Δ = 64`.
-/

namespace CSLibExtTest.MachineLearning.ETC.Regret

open MeasureTheory ProbabilityTheory Finset Real
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.ETC

section Gaussian

variable {k : ℕ}

/-- The arms of `Concentration.gaussianBandit μ` are `1`-subgaussian. -/
theorem hasSubgaussianMGF_gaussianBandit (μ : Fin k → ℝ) (i : Fin k) :
    HasSubgaussianMGF (fun x ↦ x - (Concentration.gaussianBandit μ).mean i) 1
      ((Concentration.gaussianBandit μ).law i) := by
  rw [Concentration.mean_gaussianBandit]
  exact Concentration.hasSubgaussianMGF_gaussianReal_sub (μ i)

/-- The two Gaussian arms with means `0` and `1`: the second arm is optimal. -/
noncomputable abbrev twoArms : StochasticBandit 2 := Concentration.gaussianBandit ![0, 1]

/-- Their largest mean is `1`. -/
theorem maxMean_twoArms : twoArms.maxMean = 1 := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [Concentration.mean_gaussianBandit]
  · simpa [Concentration.mean_gaussianBandit] using twoArms.mean_le_maxMean 1

/-- Their gap is `1`. -/
theorem gap_twoArms : |twoArms.mean 0 - twoArms.mean 1| = 1 := by
  simp [Concentration.mean_gaussianBandit]

/-! ## Theorem 6.1 with two arms, `m = 2` and `n = 8` -/

/-- With `m = 2` explorations of each of the two arms and the horizon `8`, Theorem 6.1 gives
`R_8 ≤ m Δ_0 + (n - m k) Δ_0 exp (-m Δ_0² / 4) = 2 + 4 exp (-1/2)`, the optimal arm contributing
nothing. -/
theorem regret_twoArms_etc_two_eight_le :
    regret twoArms (etc 2) 8 ≤ 2 + 4 * exp (-1 / 2) := by
  have h := regret_etc_le (ν := twoArms) (hasSubgaussianMGF_gaussianBandit ![0, 1]) (m := 2)
    (n := 8) (by norm_num)
  refine h.trans (le_of_eq ?_)
  simp only [maxMean_twoArms, Concentration.mean_gaussianBandit, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- This bound is below `6`: the regret over `8` rounds is less than the `n Δ_0 = 8` of always
playing the worse arm. -/
example : regret twoArms (etc 2) 8 < 6 := by
  have h := Real.exp_lt_one_iff.2 (by norm_num : (-1 / 2 : ℝ) < 0)
  linarith [regret_twoArms_etc_two_eight_le]

/-! ## The tuned two-armed bound -/

/-- For these arms and the budget `tunedBudget n 1`, the regret of explore-then-commit over `n`
rounds is at most `min (n, 1 + 4 (1 + max (0, log (n / 4))))`. -/
theorem regret_twoArms_le (n : ℕ) :
    regret twoArms (etc (tunedBudget n 1)) n ≤
      min (n : ℝ) (1 + 4 * (1 + max 0 (log (n / 4)))) := by
  have h := regret_etc_two_le (ν := twoArms) (hasSubgaussianMGF_gaussianBandit ![0, 1])
    (by rw [gap_twoArms]; norm_num) n
  rw [gap_twoArms] at h
  simpa using h

/-- At the horizon `64` the regret is at most `17`, below `n Δ = 64`. -/
example : regret twoArms (etc (tunedBudget 64 1)) 64 ≤ 17 := by
  have h := regret_twoArms_le 64
  have h16 : ((64 : ℕ) : ℝ) / 4 = 16 := by norm_num
  rw [h16] at h
  have h3 : log 16 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have he := exp_one_gt_d9.le
    calc (16 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ exp 1 ^ 3 := by gcongr
      _ = exp 3 := by rw [← exp_nat_mul]; norm_num
  have h0 : 0 ≤ log 16 := log_nonneg (by norm_num)
  rw [max_eq_right h0] at h
  linarith [min_le_right ((64 : ℕ) : ℝ) (1 + 4 * (1 + log 16))]

end Gaussian

end CSLibExtTest.MachineLearning.ETC.Regret
