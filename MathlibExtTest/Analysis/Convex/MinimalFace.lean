/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.MinimalFace

/-! Minimal convex faces of a singleton, at an inside and an outside point. -/

/-- The minimal face at the singleton's only point is the singleton itself. -/
example : Set.minimalConvexFace ({1} : Set ℝ) 1 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (Set.mem_minimalConvexFace _ _))
  exact Set.minimalConvexFace_subset (convex_singleton 1) (IsExtreme.refl ℝ _) (by simp)

/-- The intersection is universal if the point is outside the singleton. -/
example : Set.minimalConvexFace ({1} : Set ℝ) 0 = Set.univ := by
  apply Set.minimalConvexFace_eq_univ_of_not_mem
  simp
