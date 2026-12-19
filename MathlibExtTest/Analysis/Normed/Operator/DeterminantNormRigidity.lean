/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Operator.DeterminantNormRigidity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Prod

open Metric Set MeasureTheory Module DeterminantNormRigidity

-- Lebl II, Exercise 8.2.15: the actual matrix determinant and the Euclidean operator norm.
example {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ n := by
  have h := abs_det_le M.toEuclideanLin.toContinuousLinearMap
  change |LinearMap.det M.toEuclideanLin| ≤ _ at h
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    finrank_euclideanSpace, Fintype.card_fin] using h

-- The product norm here is the maximum norm, not the Euclidean norm.
private abbrev P := ℝ × ℝ
private noncomputable abbrev proj : P →L[ℝ] P :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem norm_proj : ‖proj‖ = 1 := by
  apply le_antisymm (proj.opNorm_le_bound zero_le_one fun x => ?_)
  · have h := proj.le_opNorm (1, 0)
    change ‖((1, 0) : P)‖ ≤ ‖proj‖ * ‖((1, 0) : P)‖ at h
    simpa [Prod.norm_def] using h
  · change ‖(x.1, (0 : ℝ))‖ ≤ 1 * ‖x‖
    simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), one_mul] using
      (le_max_left ‖x.1‖ ‖x.2‖)

private theorem det_proj : proj.det = 0 := by
  by_contra h
  have hu := (LinearMap.isUnit_iff_isUnit_det proj.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  have hi := ((Module.End.isUnit_iff _).mp hu).1
  have he := hi (show proj.toLinearMap (0, 1) = proj.toLinearMap (0, 0) from rfl)
  norm_num at he

-- A coordinate projection discards the entire area of the square, up to a null line.
example (μ : Measure P) [μ.IsAddHaarMeasure] :
    μ.real (closedBall (0 : P) 1 \ proj '' closedBall 0 1) = μ.real (closedBall 0 1) := by
  simpa only [norm_proj, one_mul, one_pow, det_proj, abs_zero, sub_zero] using
    ball_volume_deficit μ proj zero_le_one

-- The equality criterion detects a collapsed direction even with the maximum norm.
example : |proj.det| < ‖proj‖ ^ finrank ℝ P := by
  refine lt_of_le_of_ne (abs_det_le proj) fun h => ?_
  have H := (abs_det_eq_iff proj).mp h ((0, 1) : P)
  change ‖((0, 0) : P)‖ = ‖proj‖ * ‖((0, 1) : P)‖ at H
  norm_num [Prod.norm_def, norm_proj] at H

-- Conversely a negative scalar dilation of a square realizes equality, as does the zero map.
example (a : ℝ) : let A := a • ContinuousLinearMap.id ℝ P
    |A.det| = ‖A‖ ^ finrank ℝ P := by
  intro A; apply (abs_det_eq_iff A).mpr; intro x
  simp [A, norm_smul, ContinuousLinearMap.norm_id]

-- In dimension zero the absolute determinant of the zero endomorphism is one.
example : |(0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)).det| = 1 := by
  have H := (abs_det_eq_iff (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))).mpr
    (by simp)
  simpa only [finrank_euclideanSpace, Fintype.card_fin, pow_zero] using H
