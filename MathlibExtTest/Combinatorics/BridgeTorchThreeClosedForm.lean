/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.BridgeTorchThreeClosedForm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt.BridgeTorchGeneralizations

example (n : ℕ) (hn : 7 ≤ n) :
    (bridgeTime 3 n : ℝ) = (n : ℝ) ^ 2 / 6 + 2 * n - 181 / 36 + (-1 : ℝ) ^ n / 4 -
      2 / 9 * Real.cos (2 * n * Real.pi / 3) :=
  bridgeTime_three_closed_form n hn

-- The first case covered by Theorem 20 (Example 22 of Ern–Sayson).
example : bridgeTime 3 7 = 17 := by
  have hcos : Real.cos (2 * (7 : ℝ) * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * (7 : ℝ) * Real.pi / 3 =
      (Real.pi - Real.pi / 3) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h := bridgeTime_three_closed_form 7 (by decide)
  simp only [Nat.cast_ofNat] at h
  rw [hcos] at h
  norm_num at h
  exact_mod_cast h
