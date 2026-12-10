/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.JacobianDeterminant
import Mathlib.Analysis.Calculus.FDeriv.Linear

open MetaMathlibExt Set MeasureTheory Filter Function
open scoped Topology

private abbrev Line := Fin 1 → ℝ
private def scale (c : ℝ) : Line →L[ℝ] Line := c • ContinuousLinearMap.id ℝ Line

private theorem det_scale (c : ℝ) (x : Line) : (jacobianMatrix (scale c) x).det = c := by
  rw [det_jacobianMatrix_eq_det_fderiv (scale c).differentiableAt, (scale c).fderiv]
  change ((c • LinearMap.id : Line →ₗ[ℝ] Line)).det = c
  simp

-- The equality with the intrinsic determinant also works for a singular linear map.
example : (jacobianMatrix (scale 0) 0).det = 0 := det_scale 0 0

-- The signed determinant of the composition of dilations by two and minus three is minus six.
example : (jacobianMatrix (scale (-3) ∘ scale 2) 0).det = -6 := by
  rw [det_jacobianMatrix_comp (scale 2).differentiableAt (scale (-3)).differentiableAt,
    det_scale, det_scale]
  norm_num

-- A differentiable left inverse to doubling has reciprocal determinant at the origin.
example : (jacobianMatrix (scale (1 / 2)) (scale 2 0)).det = 1 / 2 := by
  have hlocal : scale (1 / 2) ∘ scale 2 =ᶠ[𝓝 (0 : Line)] id := by
    apply Eventually.of_forall
    intro x
    ext i
    simp [scale]
  have H := (det_jacobianMatrix_of_localLeftInverse (scale 2).differentiableAt
    (scale (1 / 2)).differentiableAt hlocal).2
  rw [det_scale 2 0] at H
  simpa only [one_div] using H

-- Doubling the unit interval contributes weight two in the integral (not its reciprocal).
example (h : Line → ℝ) : (∫ y in (scale 2) '' Icc 0 1, h y) =
    ∫ x in Icc 0 1, 2 * h (scale 2 x) := by
  have hi : Injective (scale 2) := by
    intro x y heq
    funext i
    have hi := congrFun heq i
    simpa [scale] using hi
  simpa only [det_scale, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using integral_image_eq_integral_abs_det_jacobianMatrix measurableSet_Icc
    (s := Icc (0 : Line) 1) hi.injOn (fun _ _ => (scale 2).differentiableAt) h
