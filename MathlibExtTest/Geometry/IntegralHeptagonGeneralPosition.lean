/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.IntegralHeptagonGeneralPosition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open MathlibExt.Geometry.IntegralHeptagonGeneralPositionAMR38Problem0008Wanted

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev height : ℝ := Real.sqrt 2002 * (3144 / 17)

-- Four vertices read directly from Figure 1. The two horizontal chords have different midpoints.
private noncomputable def p₀ : Plane := !₂[0, 0]
private noncomputable def p₁ : Plane := !₂[22270, 0]
private noncomputable def p₃ : Plane := !₂[245363 / 17, height]
private noncomputable def p₅ : Plane := !₂[56068 / 17, height]

-- Matrix (1), distance from the first vertex to the fourth.
example : dist p₃ p₀ = 16637 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 16637)).mp
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change (245363 / 17 - 0 : ℝ) ^ 2 + (height - 0) ^ 2 = 16637 ^ 2
  have hs : Real.sqrt 2002 ^ 2 = 2002 := Real.sq_sqrt (by norm_num)
  unfold height
  linear_combination (3144 / 17 : ℝ) ^ 2 * hs

-- The fourth vertex is strictly above the horizontal line through the first two.
example : ¬ Collinear ℝ {p₀, p₁, p₃} := by
  intro hc
  have hne : p₀ ≠ p₁ := by
    intro h
    have hx := congrArg (fun p : Plane => p 0) h
    change (0 : ℝ) = 22270 at hx
    norm_num at hx
  have hm := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp : p₃ ∈ _) hne
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  rw [AffineMap.lineMap_apply] at ht
  have hy := congrArg (fun p : Plane => p 1) ht
  change t * (0 - 0) + 0 = height at hy
  simp only [sub_self, mul_zero, add_zero] at hy
  have hh : 0 < height := by positivity
  exact hh.ne' hy.symm

-- A center would have to lie on both vertical perpendicular bisectors.
example : ¬ EuclideanGeometry.Cospherical {p₀, p₁, p₃, p₅} := by
  intro hc
  obtain ⟨c, r, hr⟩ := (EuclideanGeometry.cospherical_def _).mp hc
  have h₀₁ := congrArg (fun d : ℝ => d ^ 2) ((hr p₀ (by simp)).trans (hr p₁ (by simp)).symm)
  have h₃₅ := congrArg (fun d : ℝ => d ^ 2) ((hr p₃ (by simp)).trans (hr p₅ (by simp)).symm)
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h₀₁ h₃₅
  change (0 - c 0) ^ 2 + (0 - c 1) ^ 2 = (22270 - c 0) ^ 2 + (0 - c 1) ^ 2 at h₀₁
  change (245363 / 17 - c 0) ^ 2 + (height - c 1) ^ 2 =
    (56068 / 17 - c 0) ^ 2 + (height - c 1) ^ 2 at h₃₅
  have hfirst : c 0 = 11135 := by nlinarith only [h₀₁]
  have hsecond : c 0 = 301431 / 34 := by nlinarith only [h₃₅]
  rw [hfirst] at hsecond
  norm_num at hsecond

example : integralHeptagonInGeneralPosition := integralHeptagonInGeneralPosition_holds
