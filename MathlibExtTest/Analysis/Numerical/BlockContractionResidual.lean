/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.BlockContractionResidual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Function

namespace MathlibExtTest.Analysis.Numerical

open MathlibExt.Analysis.Numerical

private noncomputable def doubleShift (x : ℝ × ℝ) : ℝ × ℝ := (2 * x.2, 0)

private theorem doubleShift_lipschitz : LipschitzWith 2 doubleShift := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Prod.dist_eq, doubleShift, dist_self, NNReal.coe_ofNat]
  have h₂ : dist x.2 y.2 ≤ max (dist x.1 y.1) (dist x.2 y.2) := le_max_right _ _
  apply max_le
  · calc
      dist (2 * x.2) (2 * y.2) = 2 * dist x.2 y.2 := by
        simp only [Real.dist_eq]
        rw [show 2 * x.2 - 2 * y.2 = 2 * (x.2 - y.2) by ring, abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * max (dist x.1 y.1) (dist x.2 y.2) := mul_le_mul_of_nonneg_left h₂ zero_le_two
  · exact mul_nonneg zero_le_two (dist_nonneg.trans h₂)

private theorem doubleShift_iterate_two : LipschitzWith 0 (doubleShift^[2]) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx (z : ℝ × ℝ) : (doubleShift^[2]) z = (0, 0) := by
    simp [Function.iterate_succ_apply, doubleShift]
  simp [hx]

example (x : ℝ × ℝ) : dist x (0, 0) ≤ 3 * dist (doubleShift x) x := by
  have h := dist_fixed_le_of_contracting_iterate doubleShift_lipschitz
    (show ContractingWith 0 (doubleShift^[2]) from ⟨by norm_num, doubleShift_iterate_two⟩)
    (p := (0, 0)) (by simp [IsFixedPt, doubleShift]) x
  norm_num [Finset.sum_range_succ] at h
  exact h

-- The certificate is sharp at a point where the one-step residual alone is too small.
example : dist ((3, 1) : ℝ × ℝ) (0, 0) =
    3 * dist (doubleShift (3, 1)) (3, 1) := by
  norm_num [doubleShift, Prod.dist_eq, Real.dist_eq, max_def]

example : dist (doubleShift (0, 1)) (doubleShift (0, 0)) >
    dist ((0, 1) : ℝ × ℝ) (0, 0) := by
  norm_num [doubleShift, Prod.dist_eq, Real.dist_eq, max_def]

end MathlibExtTest.Analysis.Numerical
