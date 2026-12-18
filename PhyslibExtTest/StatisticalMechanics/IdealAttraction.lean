/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.StatisticalMechanics.IdealAttraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the ideal-attraction transform

## i. Overview

An affine pressure has a negative maximizing shift. A second example cancels the quadratic
cost, leaving a branch unbounded above.

## ii. Examples
-/

open StatisticalMechanics.IdealAttraction

-- At strength 2 and inverse temperature 3 the branch is `-4 - 6u - 3u²`.
example : IsActiveShift (fun x => -x.2) ⟨2, by norm_num⟩ (⟨3, by norm_num⟩, 4) (-1) := by
  apply isMaxOn_univ_iff.mpr
  intro u
  simp only [branch, shiftedParameter]
  linarith [sq_nonneg (u + 1)]

example : transform (fun x => -x.2) ⟨2, by norm_num⟩ (⟨3, by norm_num⟩, 4) = -1 := by
  unfold transform
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro u
    simp only [branch, shiftedParameter]
    linarith [sq_nonneg (u + 1)]
  · intro w hw
    refine ⟨-1, ?_⟩
    norm_num [branch, shiftedParameter]
    exact hw

-- The real supremum convention does not require a boundedness hypothesis in the API.
example : transform (fun x => x.2 + x.2 ^ 2 / 2) ⟨1, one_pos⟩ (⟨1, one_pos⟩, 0) = 0 := by
  unfold transform
  apply Real.iSup_of_not_bddAbove
  have h : branch (fun x => x.2 + x.2 ^ 2 / 2) ⟨1, one_pos⟩ (⟨1, one_pos⟩, 0) = id := by
    funext u
    simp [branch, shiftedParameter]
  rw [h, Set.range_id]
  exact not_bddAbove_univ
