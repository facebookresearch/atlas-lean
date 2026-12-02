/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

namespace MathlibExt.Analysis.Ramanujan

/-- The approximation obtained by keeping only `n = 0` in Ramanujan's formula (44)
for `1/π` and taking its reciprocal overshoots `π` by less than `8 · 10⁻⁸`.
This bound uses independent bounds on `π`, not the infinite series identity. -/
public theorem ramanujan1103_one_term_error :
    0 < 9801 / (2 * Real.sqrt 2 * 1103) - Real.pi ∧
      9801 / (2 * Real.sqrt 2 * 1103) - Real.pi < 8 / 10 ^ 8 := by
  have hs : 1.41421356237309504880 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have ht : Real.sqrt 2 < 1.41421356237309504881 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h : 9801 / (2 * Real.sqrt 2 * 1103) = (9801 / 4412 : ℝ) * Real.sqrt 2 := by
    rw [div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

end MathlibExt.Analysis.Ramanujan
