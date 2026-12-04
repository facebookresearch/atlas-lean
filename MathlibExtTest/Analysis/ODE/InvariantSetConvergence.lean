/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.InvariantSetConvergence

/-! Tests for finite-horizon convergence on an invariant set: the Grönwall recursion on a
concrete sequence, a drifting step against a rest point for which the bound is attained, so its
`(Cs + Cx) H h` term cannot be dropped, and boundary probes showing that the hypotheses
`0 ≤ u 0` and `y₀ ∈ S` cannot be dropped. -/

open Set Real

namespace MathlibExtTest.Analysis.ODE.InvariantSetConvergence

open MathlibExt.Analysis.ODE.OneStepMethod

/-- The recursion bound on the sequence `u k = 2 ^ k` with `L h = 1` and `δ = 0`: `2 ^ k ≤ e ^ k`
for `k ≤ 5`. -/
example : ∀ k : ℕ, k ≤ 5 → (2 : ℝ) ^ k ≤ exp (1 * 1 * k) * ((2 : ℝ) ^ 0 + k * 0) :=
  le_exp_mul_of_le_one_add_mul (u := fun k => (2 : ℝ) ^ k) (L := 1) (h := 1) (N := 5)
    (by norm_num) le_rfl (by positivity) fun k _ => by rw [pow_succ]; norm_num [mul_comm]

/-- The step `p ↦ p + 1` with field `0` has local defect `1 = Cs h²` at `h = 1`, against the
rest point `0` (`Cx = 0`, `K = 0`). From `y₀ = 0`, three steps reach `3`, and the bound with
`H = 3` is `exp 0 * (0 + (1 + 0) * 3 * 1) = 3`: it is attained. -/
example : ‖(fun p : ℝ => p + 1)^[3] 0 - (fun _ : ℝ => (0 : ℝ)) (3 * 1)‖ ≤
    exp (0 * 3) * (‖(0 : ℝ) - 0‖ + (1 + 0) * 3 * 1) :=
  norm_iterate_sub_le_of_defect (S := univ) (Φ := fun p => p + 1) (F := fun _ => 0)
    (x := fun _ => 0) le_rfl zero_le_one le_rfl one_pos (fun _ _ => mem_univ _)
    (fun _ _ _ _ => by simp) (fun p _ => by norm_num) (fun _ _ => mem_univ _)
    (fun _ _ _ => by simp) (mem_univ _) (by norm_num)

/-- The left side above is exactly `3`, so the bound is sharp. -/
example : ‖(fun p : ℝ => p + 1)^[3] 0 - (fun _ : ℝ => (0 : ℝ)) (3 * 1)‖ = 3 := by
  norm_num [Function.iterate_succ_apply']

/-- **`0 ≤ u 0` is needed.** With `N = 1`, `L h = 1` and `δ = 0`, the values `u 0 = -1` and
`u 1 = -2` satisfy the recursion `u 1 ≤ 2 u 0`, but `u 1 ≤ e (u 0 + 0)` fails. -/
example : (-2 : ℝ) ≤ (1 + 1 * 1) * (-1) + 0 ∧ ¬ ((-2 : ℝ) ≤ exp (1 * 1 * 1) * (-1 + 1 * 0)) := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := Real.add_one_lt_exp (show (1 * 1 * 1 : ℝ) ≠ 0 by norm_num)
  norm_num at h this
  linarith

/-- **`y₀ ∈ S` is needed.** On `ℝ` with `S = {0}`, `Φ p = 2 p`, `F = 0`, `x = 0`,
`K = Cs = Cx = 0` and `h = H = 1`, every hypothesis of `norm_iterate_sub_le_of_defect` except
`y₀ ∈ S` holds, yet from `y₀ = 1` one step has error `2` against the bound
`exp 0 · (1 + 0) = 1`. -/
example :
    (∀ p ∈ ({0} : Set ℝ), 2 * p ∈ ({0} : Set ℝ)) ∧
    (∀ p ∈ ({0} : Set ℝ), ∀ q ∈ ({0} : Set ℝ), ‖(0 : ℝ) - 0‖ ≤ 0 * ‖p - q‖) ∧
    (∀ p ∈ ({0} : Set ℝ), ‖2 * p - p - (1 : ℝ) • (0 : ℝ)‖ ≤ 0 * 1 ^ 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ∈ ({0} : Set ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t → t + 1 ≤ 1 → ‖(0 : ℝ) - 0 - (1 : ℝ) • (0 : ℝ)‖ ≤ 0 * 1 ^ 2) ∧
    (((1 : ℕ) : ℝ) * 1 ≤ 1) ∧
    ¬ (‖(fun p : ℝ => 2 * p)^[1] 1 - (fun _ : ℝ => (0 : ℝ)) ((1 : ℕ) * 1)‖ ≤
      exp (0 * 1) * (‖(1 : ℝ) - 0‖ + (0 + 0) * 1 * 1)) := by
  refine ⟨fun p hp => ?_, fun _ _ _ _ => by simp, fun p hp => ?_, fun _ _ => rfl,
    fun _ _ _ => by simp, by norm_num, by norm_num⟩
  · rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp, mul_zero]
  · rw [Set.mem_singleton_iff] at hp
    simp [hp]

end MathlibExtTest.Analysis.ODE.InvariantSetConvergence
