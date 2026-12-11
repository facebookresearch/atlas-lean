/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.AxlerInnerProductExercises

open InnerProductInequalities
open scoped InnerProductSpace

-- The complex witness: `1` and `i` satisfy the Pythagorean identity without being orthogonal.
example : ∃ f g : ℂ, ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 ∧ ⟪f, g⟫_ℂ ≠ 0 :=
  exists_complex_pythagorean_not_orthogonal

-- With `a = 1, b = c = d = 2` the inequality is strict: `7 * (5 / 2) = 35 / 2 > 16`.
example : (1 + 2 + 2 + 2 : ℝ) * (1 / 1 + 1 / 2 + 1 / 2 + 1 / 2) ≠ 16 := by
  intro h
  have := ((sixteen_le_sum_mul_sum_inv (a := 1) (b := 2) (c := 2) (d := 2) one_pos two_pos
    two_pos two_pos).2.mp h).1
  norm_num at this

-- The numbers `0, 2`: the squared mean `1` is below the mean square `2`.
example : ((∑ i, ![(0 : ℝ), 2] i) / 2) ^ 2 < (∑ i, ![(0 : ℝ), 2] i ^ 2) / 2 := by
  have h := sq_mean_lt_mean_sq ![(0 : ℝ), 2] ⟨0, 1, by norm_num⟩
  simpa using h

-- Two unit vectors in the real line: the left side vanishes.
example (f g : ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    √(1 - ‖f‖ ^ 2) * √(1 - ‖g‖ ^ 2) ≤ 1 - ‖⟪f, g⟫_ℝ‖ :=
  sqrt_one_sub_sq_mul_le hf hg

-- In `ℂ`, the vectors `1` and `i` have equal norms, so `‖s + t i‖ = ‖t + s i‖`.
example (s t : ℝ) : ‖(s : ℂ) • (1 : ℂ) + (t : ℂ) • Complex.I‖ =
    ‖(t : ℂ) • (1 : ℂ) + (s : ℂ) • Complex.I‖ :=
  (norm_eq_iff_norm_smul_add_smul_eq (𝕜 := ℂ) (1 : ℂ) Complex.I).mp (by simp) s t
