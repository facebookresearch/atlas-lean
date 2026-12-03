/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.ConvexFermat
import Mathlib.Tactic.NormNum

open MetaMathlibExt

private def squareObjective (y : ℝ) : EReal := ((y ^ 2 : ℝ) : EReal)

-- A finite global minimum of a nonconstant objective gives a zero subgradient.
example : (0 : ℝ →L[ℝ] ℝ) ∈ convexSubdifferential squareObjective 0 := by
  apply (isMinOn_univ_iff_zero_mem_convexSubdifferential
    (f := squareObjective) (x := 0) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp
  rw [isMinOn_univ_iff]
  intro y
  exact EReal.coe_le_coe_iff.mpr (by simpa using sq_nonneg y)

-- A finite point with a strictly better competitor cannot have a zero subgradient.
example : (0 : ℝ →L[ℝ] ℝ) ∉ convexSubdifferential squareObjective 1 := by
  intro hzero
  have hmin := (isMinOn_univ_iff_zero_mem_convexSubdifferential
    (f := squareObjective) (x := 1) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mpr hzero
  have hle : (1 : ℝ) ^ 2 ≤ 0 ^ 2 := EReal.coe_le_coe_iff.mp (isMinOn_univ_iff.mp hmin 0)
  norm_num at hle

-- A finite candidate may minimize even if the objective is +∞ elsewhere.
example : (0 : ℝ →L[ℝ] ℝ) ∈
    convexSubdifferential (fun y : ℝ => if 0 ≤ y then (0 : EReal) else ⊤) 0 := by
  apply (isMinOn_univ_iff_zero_mem_convexSubdifferential
    (f := fun y : ℝ => if 0 ≤ y then (0 : EReal) else ⊤) (x := 0) (by simp) (by simp)).mp
  rw [isMinOn_univ_iff]
  intro y
  by_cases hy : 0 ≤ y <;> simp [hy]

-- A minimum at +∞ does not give a zero subgradient.
example (x : ℝ) : IsMinOn (fun _ : ℝ => (⊤ : EReal)) Set.univ x ∧
    (0 : ℝ →L[ℝ] ℝ) ∉ convexSubdifferential (fun _ => ⊤) x := by
  simp [isMinOn_univ_iff, mem_convexSubdifferential_iff]

-- A minimum at −∞ does not give a zero subgradient either.
example (x : ℝ) : IsMinOn (fun _ : ℝ => (⊥ : EReal)) Set.univ x ∧
    (0 : ℝ →L[ℝ] ℝ) ∉ convexSubdifferential (fun _ => ⊥) x := by
  simp [isMinOn_univ_iff, mem_convexSubdifferential_iff]
