/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.QuadraticPicard
import Mathlib.Tactic.NormNum

/-! # First iterates, a sharp error case, and the two-sided local convergence assertion -/

open Real Filter Topology

namespace QuadraticPicardTest

-- At a negative input the first step goes down and the second step goes up.
example : quadraticPicard 1 (-1 / 2) = 1 / 2 ∧ quadraticPicard 2 (-1 / 2) = 17 / 24 := by
  rw [(quadraticPicard_first_two (-1 / 2)).1, (quadraticPicard_first_two (-1 / 2)).2]
  norm_num

-- The geometric bound is already an equality at n=0, x=1/2.
example : |quadraticPicard 0 (1 / 2) - 1 / (1 - 1 / 2)| =
    |(1 / 2 : ℝ)| ^ (0 + 1 : ℕ) / (1 - |(1 / 2 : ℝ)|) := by
  norm_num [quadraticPicard]

-- The estimate forces every iterate to take the initial value at the origin.
example (n : ℕ) : quadraticPicard n 0 = 1 := by
  have he := quadraticPicard_error_le n (x := 0) (by norm_num)
  exact sub_eq_zero.mp (by simpa using he)

-- Near the negative end the estimate still works; it does not assume positive x.
example (n : ℕ) : |quadraticPicard n (-3 / 4) - 4 / 7| ≤ 4 * (3 / 4 : ℝ) ^ (n + 1) := by
  have h := quadraticPicard_error_le n (x := -3 / 4) (by norm_num)
  norm_num at h ⊢
  linarith

-- The book asks for some positive radius and the same sequence for every point in it.
example : ∃ h : ℝ, 0 < h ∧ ∀ x : ℝ, |x| < h →
    Tendsto (fun n ↦ quadraticPicard n x) atTop (𝓝 (1 / (1 - x))) :=
  ⟨1, zero_lt_one, fun _ hx ↦ tendsto_quadraticPicard hx⟩

end QuadraticPicardTest
