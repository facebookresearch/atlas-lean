/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.MaximumOnExtremePoints

/-! # Boundary and degenerate cases of convex maximization -/

@[expose] public section

open Set

-- Every point of a singleton is a maximizer, but its intrinsic frontier is empty.
example (x : ℝ) : IsMaxOn id {x} x ∧ intrinsicFrontier ℝ ({x} : Set ℝ) = ∅ := by
  exact ⟨fun y hy => le_of_eq (mem_singleton_iff.mp hy), intrinsicFrontier_singleton x⟩

-- The right endpoint maximizes the identity nonconstantly on a nondegenerate interval.
example {a b : ℝ} (h : a < b) : b ∈ intrinsicFrontier ℝ (Icc a b) :=
  (convexOn_id (convex_Icc a b)).isMaxOn_mem_intrinsicFrontier
    (right_mem_Icc.mpr h.le) (fun _ hy => hy.2) ⟨a, left_mem_Icc.mpr h.le, h⟩
