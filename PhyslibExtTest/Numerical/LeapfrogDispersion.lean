/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Numerical.LeapfrogDispersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for leapfrog dispersion -/

open Real

namespace PhyslibExtTest.LeapfrogDispersion

/-- One drift followed by one kick at unit frequency and unit step size, from `(1, 0)`. -/
private def orbit : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (x, v) := orbit n
    let next := x + v
    (next, v - next)

example : (orbit 0).1 = 1 ∧ (orbit 1).1 = 1 ∧ (orbit 2).1 = 0 ∧ (orbit 3).1 = -1 ∧
    (orbit 4).1 = -1 ∧ (orbit 5).1 = 0 ∧ (orbit 6).1 = 1 := by decide

example :
    let θ := π / 3
    (∃ A φ : ℝ, ∀ n : ℕ, ((orbit n).1 : ℝ) = A * cos (n * θ + φ)) ∧
      (∀ N : ℕ, 0 < N → (N : ℝ) < N * θ) ∧ (θ - 1) * ((0 : ℕ) : ℝ) = 0 := by
  have hx (n : ℕ) : ((orbit (n + 1)).1 : ℝ) = (orbit n).1 + 1 * (orbit n).2 := by
    simp [orbit]
  have hv (n : ℕ) :
      ((orbit (n + 1)).2 : ℝ) = (orbit n).2 - 1 * (1 : ℝ) ^ 2 * (orbit (n + 1)).1 := by
    simp [orbit]
  have hd := WantedExt.Physics.leapfrog_dispersion (ω := 1) (h := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => (orbit n).1) (fun n => (orbit n).2) hx hv
  have hθ : 2 * arcsin ((1 : ℝ) * 1 / 2) = π / 3 := by
    rw [one_mul, ← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    ring
  dsimp only at hd
  rw [hθ, div_one] at hd
  refine ⟨hd.1.2.2, fun N hN => ?_, by simp⟩
  simpa only [mul_one] using mul_lt_mul_of_pos_left hd.2.1 (Nat.cast_pos.mpr hN)

end PhyslibExtTest.LeapfrogDispersion
