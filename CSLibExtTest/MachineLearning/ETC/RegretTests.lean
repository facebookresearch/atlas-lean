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

* At the end of the exploration, `n = m k`, the commitment term of `regret_etc_le` vanishes and
  the bound is `m ∑ Δ_i`.
* With `m = 0`, a case the source excludes, the bound is `n ∑ Δ_i`.
* With two arms, `regret_etc_two_le` gives `R_n ≤ n Δ` at every horizon, so `R_1 ≤ Δ`.
* The hypotheses are satisfiable: Gaussian rewards with variance `1` are `1`-subgaussian (the
  Gaussian fixtures of `ConcentrationTests`). For two Gaussian arms with means `0` and `1`,
  whose second arm is optimal, and the budget `tunedBudget n 1`, the regret is at most
  `min (n, 1 + 4 (1 + max (0, log (n / 4))))`; at the horizon `64` this is at most `17`, below
  `n Δ = 64`.
-/

namespace CSLibExtTest.MachineLearning.ETC.Regret

open MeasureTheory ProbabilityTheory Finset Real
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.ETC

/-! ## The bound of Theorem 6.1 at the end of the exploration and without exploration -/

section General

variable {k : ℕ}

/-- At the end of the exploration, `n = m k`, the bound of `regret_etc_le` is `m ∑ Δ_i`. -/
example [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (m : ℕ) :
    regret ν (etc m) (m * k) ≤ m * ∑ i, (ν.maxMean - ν.mean i) := by
  simpa using regret_etc_le hν (le_refl (m * k))

/-- With `m = 0` no round explores, and the bound of `regret_etc_le` is `n ∑ Δ_i`. -/
example [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (n : ℕ) :
    regret ν (etc 0) n ≤ n * ∑ i, (ν.maxMean - ν.mean i) := by
  simpa using regret_etc_le hν (m := 0) (n := n) (by simp)

end General

/-! ## Two arms -/

section TwoArms

/-- With two arms, the regret of the tuned explore-then-commit is at most `n Δ` at every
horizon. -/
example {ν : StochasticBandit 2}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i))
    (hΔ : 0 < |ν.mean 0 - ν.mean 1|) (n : ℕ) :
    regret ν (etc (tunedBudget n |ν.mean 0 - ν.mean 1|)) n ≤ n * |ν.mean 0 - ν.mean 1| :=
  (regret_etc_two_le hν hΔ n).trans (min_le_left _ _)

/-- At the horizon `1`, the regret is at most the gap. -/
example {ν : StochasticBandit 2}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i))
    (hΔ : 0 < |ν.mean 0 - ν.mean 1|) :
    regret ν (etc (tunedBudget 1 |ν.mean 0 - ν.mean 1|)) 1 ≤ |ν.mean 0 - ν.mean 1| := by
  simpa using (regret_etc_two_le hν hΔ 1).trans (min_le_left _ _)

end TwoArms

/-! ## Two Gaussian arms -/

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

/-- Their gap is `1`. -/
theorem gap_twoArms : |twoArms.mean 0 - twoArms.mean 1| = 1 := by
  simp [Concentration.mean_gaussianBandit]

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
