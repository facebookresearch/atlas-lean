/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.RightHalfPlaneRootCount
import Mathlib.Tactic.NormNum

/-! A repeated unstable root counts twice; a root on the imaginary axis does not count. -/

open Polynomial Set

example : ((X - C 1 : ℂ[X]) ^ 2).rightHalfPlaneRootCount = 2 := by
  classical
  rw [rightHalfPlaneRootCount, finsum_mem_def, finsum_eq_single _ (1 : ℂ)]
  · simp [Set.indicator, rootMultiplicity_X_sub_C_pow]
  · intro z hz
    have hn : ¬ ((X - C 1 : ℂ[X]) ^ 2).IsRoot z := by
      simpa [IsRoot.def, sub_eq_zero] using hz
    simp [rootMultiplicity_eq_zero hn]

example : (X : ℂ[X]).rightHalfPlaneRootCount = 0 := by
  classical
  rw [rightHalfPlaneRootCount, finsum_mem_def]
  apply finsum_eq_zero_of_forall_eq_zero
  intro z
  by_cases h : 0 < z.re
  · have hz : z ≠ 0 := fun he => by simp [he] at h
    simp [Set.indicator, h, rootMultiplicity_eq_zero (show ¬ (X : ℂ[X]).IsRoot z by
      simpa [IsRoot.def] using hz)]
  · simp [Set.indicator, h]
