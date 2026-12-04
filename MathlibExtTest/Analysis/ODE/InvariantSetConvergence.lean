/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.InvariantSetConvergence

/-! Tests for finite-horizon convergence on an invariant set: the Grönwall recursion on a
concrete sequence, and a drifting step against a rest point for which the bound is attained, so
its `(Cs + Cx) H h` term cannot be dropped. -/

open Set Real

namespace MathlibExtTest.Analysis.ODE.InvariantSetConvergence

open MathlibExt.Analysis.ODE.OneStepMethod

/-- The recursion bound on the sequence `u k = 2 ^ k` with `L h = 1` and `δ = 0`: `2 ^ k ≤ e ^ k`
for `k ≤ 5`. -/
example : ∀ k : ℕ, k ≤ 5 → (2 : ℝ) ^ k ≤ exp (1 * 1 * k) * ((2 : ℝ) ^ 0 + k * 0) :=
  le_exp_mul_of_le_one_add_mul (u := fun k => (2 : ℝ) ^ k) (L := 1) (h := 1) (N := 5)
    (by norm_num) le_rfl (fun k _ => by positivity) fun k _ => by rw [pow_succ]; norm_num [mul_comm]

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

end MathlibExtTest.Analysis.ODE.InvariantSetConvergence
