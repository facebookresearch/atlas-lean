/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.NumberTheory.ShiftedFloorResidueSums
import Mathlib.Tactic.NormNum

/-! Tests of the exceptional first residue, the zero residue represented by `m`, and the
empty range of denominators. For `n = 4` the shifted quotients are `4, 2, 1, 1`; the
uncorrected sum for residue one would give `5` rather than `2`. -/

open MetaMathlibExt

example : (shiftedFloorResidueCount 4 (1 / 2) (1 / 2) 1 2 : ℤ) = 2 := by
  have h := (shiftedFloorResidueCount_eq_sum_floor_sub 4 2 (by decide) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

example : (shiftedFloorResidueCount 4 (1 / 2) (1 / 2) 2 2 : ℤ) = 2 := by
  have h := (shiftedFloorResidueCount_eq_sum_floor_sub 4 2 (by decide) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 2 (by decide)
      (by decide)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

example (m : ℕ) (hm : 2 ≤ m) : (shiftedFloorResidueCount 0 0 0 1 m : ℤ) = 0 := by
  simpa using (shiftedFloorResidueCount_eq_sum_floor_sub 0 m hm 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
