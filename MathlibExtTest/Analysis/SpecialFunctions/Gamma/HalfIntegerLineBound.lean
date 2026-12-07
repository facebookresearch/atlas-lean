/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerLineBound

open Complex Real

-- The lines `Re s = -3/2` and `Re s = -1/2`, at `n = -2` and `n = -1`.
example : ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ |t| →
    c * |t| ^ (-A) * Real.exp (-(π / 2) * |t|) ≤ ‖Gamma (-3 / 2 + t * I)‖ := by
  obtain ⟨c, A, hc, hA, h⟩ := exists_le_norm_Gamma_int_add_half (-2)
  refine ⟨c, A, hc, hA, fun t ht => ?_⟩
  convert h t ht using 4
  push_cast
  ring

example : ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ |t| →
    c * |t| ^ (-A) * Real.exp (-(π / 2) * |t|) ≤ ‖Gamma (-1 / 2 + t * I)‖ := by
  obtain ⟨c, A, hc, hA, h⟩ := exists_le_norm_Gamma_int_add_half (-1)
  refine ⟨c, A, hc, hA, fun t ht => ?_⟩
  convert h t ht using 4
  push_cast
  ring

-- In particular `Γ` has no zero on these lines away from the real axis.
example (n : ℤ) (t : ℝ) (ht : 1 ≤ |t|) : Gamma ((n : ℂ) + 1 / 2 + t * I) ≠ 0 := by
  obtain ⟨c, A, hc, -, h⟩ := exists_le_norm_Gamma_int_add_half n
  have hpos : 0 < c * |t| ^ (-A) * Real.exp (-(π / 2) * |t|) := by
    have : 0 < |t| := one_pos.trans_le ht
    positivity
  exact norm_pos_iff.1 (hpos.trans_le (h t ht))
