/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CompletionCellRange
import Mathlib.Tactic

open MathlibExt.GameTheory.CompletionCellRange

example : ¬∃ X, Fills (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => 1) X ∧ X true false=2 := by
  rw [interval _ _ _ _ (by simp) (by simp) (by simp)]; norm_num [Set.mem_Icc]
