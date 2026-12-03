/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.InhomogeneousLinearBirthDeath

@[expose] public section

open Real Filter Topology Set MathlibExt.Probability.InhomogeneousLinearBirthDeath

namespace MathlibExtTest.Probability.BranchingProcess.InhomogeneousLinearBirthDeath

/-! ### Initial condition -/

/-- At the starting time the population is one individual. -/
example (b d : ℝ → ℝ) (s : ℝ) : prob b d s s 1 = 1 := by simp [prob_self]
example (b d : ℝ → ℝ) (s : ℝ) : prob b d s s 0 = 0 := by simp [prob_self]
example (b d : ℝ → ℝ) (s : ℝ) : prob b d s s 4 = 0 := by simp [prob_self]

/-! ### Non-vacuity of `IsForwardSolution` -/

/-- Kendall's law with the time-varying birth rate `b t = 1 + t ^ 2` and death rate
`d t = 1 / 2` solves the forward equations from one individual at time `0`. -/
example : IsForwardSolution (fun t ↦ 1 + t ^ 2) (fun _ ↦ 1 / 2) 0
    (prob (fun t ↦ 1 + t ^ 2) (fun _ ↦ 1 / 2) 0) :=
  isForwardSolution_prob (by fun_prop) continuousOn_const (fun u _ ↦ by positivity)
    (fun _ _ ↦ by norm_num)

/-- A rate continuous only on `[s, ∞)` is allowed: `b t = √t` from `s = 0`. -/
example : IsForwardSolution (fun t ↦ √t) (fun _ ↦ 1) 0 (prob (fun t ↦ √t) (fun _ ↦ 1) 0) :=
  isForwardSolution_prob (by fun_prop) continuousOn_const (fun u _ ↦ sqrt_nonneg u)
    (fun _ _ ↦ zero_le_one)

/-! ### Uniqueness and survival -/

/-- Any solution of the forward equations has Kendall's extinction probability. -/
example {b d : ℝ → ℝ} {p : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d 0 p)
    (hb : ContinuousOn b (Ici 0)) (hd : ContinuousOn d (Ici 0)) (hd0 : ∀ u, 0 ≤ u → 0 ≤ d u) :
    p 3 0 = extinctionProb b d 0 3 :=
  hp.eq_extinctionProb hb hd hd0 (by norm_num)

/-- Pure birth (`d = 0`): survival is certain. -/
example (b : ℝ → ℝ) (s : ℝ) : survivalProb b (fun _ ↦ 0) s = 1 := by
  simp [survivalProb]

/-- Critical constant rates: extinction is certain. -/
example (s : ℝ) : survivalProb (fun _ ↦ 1) (fun _ ↦ 1) s = 0 :=
  survivalProb_eq_zero_of_le one_pos fun _ _ ↦ le_rfl

/-- A birth rate that stays below the death rate: extinction is certain. -/
example (s : ℝ) : survivalProb (fun t ↦ 1 - exp (-t)) (fun _ ↦ 1) s = 0 :=
  survivalProb_eq_zero_of_le one_pos fun u _ ↦ by linarith [exp_pos (-u)]

/-! ### Constant rates -/

/-- With constant rates the law is the constant-rate law `LinearBirthDeath.prob`. -/
example (n : ℕ) : prob (fun _ ↦ 2) (fun _ ↦ 1) 1 3 n =
    MathlibExt.Probability.LinearBirthDeath.prob 2 1 2 n := by
  rw [prob_const (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Haldane's survival probability of the supercritical constant-rate process:
`1 - d / b = 1 / 2` for `b = 2`, `d = 1`. -/
example (s : ℝ) : survivalProb (fun _ ↦ 2) (fun _ ↦ 1) s = 1 / 2 := by
  rw [survivalProb_const (by norm_num) (by norm_num)]
  norm_num

/-- A birth rate `b t = 2 - exp (-t)` rising to `2` with death rate `1`: the survival probability
of a late start tends to `1 - 1 / 2`. -/
example : Tendsto (survivalProb (fun t ↦ 2 - exp (-t)) (fun _ ↦ 1)) atTop (𝓝 (1 - 1 / 2)) := by
  refine tendsto_survivalProb_atTop (a := 0) zero_le_one (by norm_num) (by fun_prop) ?_
  have := (tendsto_exp_neg_atTop_nhds_zero).const_sub (2 : ℝ)
  simpa using this

end MathlibExtTest.Probability.BranchingProcess.InhomogeneousLinearBirthDeath
