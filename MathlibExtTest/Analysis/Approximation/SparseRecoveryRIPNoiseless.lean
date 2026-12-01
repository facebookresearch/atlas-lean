/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.SparseRecoveryRIPNoiseless
import Mathlib.Tactic.NormNum

open Finset Matrix MathlibExt.Analysis.Approximation.SparseRestrictedIsometry
  MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted

namespace MathlibExtTest.Analysis.Approximation.SparseRecoveryRIPNoiseless

-- For the identity measurement, the recovered signal is forced to be x = (-3).
-- With S empty and δ = 0, the entire omitted mass is 3 and the scaled bound is 6.
example : √(∑ j : Fin 1, ((fun _ : Fin 1 => (-3 : ℝ)) j - (-3)) ^ 2) = 0 ∧
    2 * (1 + √2 * 0 / (1 - 0)) / (1 - √2 * 0 / (1 - 0)) / √1 *
      ∑ j ∈ (∅ : Finset (Fin 1))ᶜ, |(fun _ : Fin 1 => (-3 : ℝ)) j| = 6 := by
  norm_num [Fin.sum_univ_one]

-- Client of the theorem: exact feasibility under the identity forces the competing vector.
example (hΦ : HasRIP (1 : Matrix (Fin 1) (Fin 1) ℝ) (2 * 1) 0) :
    √(∑ j : Fin 1, ((fun _ : Fin 1 => (-3 : ℝ)) j - (-3)) ^ 2) ≤ 6 := by
  let x : Fin 1 → ℝ := fun _ => -3
  have hδ : (0 : ℝ) < √2 - 1 := by
    rw [sub_pos, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hmin (w : Fin 1 → ℝ) (hw : (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w = 1 *ᵥ x) :
      ∑ j, |x j| ≤ ∑ j, |w j| := by
    simp only [one_mulVec] at hw
    simp [hw]
  have h := sqrt_sum_sq_sub_le_of_hasRIP (s := 1) (by norm_num) hΦ hδ
    (x := x) (xhat := x) rfl hmin (S := ∅) (by simp)
  convert h using 1
  norm_num [x, Fin.sum_univ_one]

end MathlibExtTest.Analysis.Approximation.SparseRecoveryRIPNoiseless
