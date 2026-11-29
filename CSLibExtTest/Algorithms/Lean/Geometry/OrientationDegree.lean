/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.OrientationDegree
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Tests for the algebraic degree of planar orientation -/

open Cslib.Algorithms.Lean.Geometry MvPolynomial

-- Nonzero origin and six distinct coordinates: the positive classifier detects a right turn.
example : eval (orientationCoords (1, 2) (3, 5) (7, 4)) (-orientationDet) = 14 := by
  rw [map_neg, eval_orientationDet, neg_neg]
  norm_num [direction, cross]

-- Interchanging the last two points reverses the sign for every input.
example (p q r : ℝ × ℝ) :
    eval (orientationCoords p r q) orientationDet =
      -eval (orientationCoords p q r) orientationDet := by
  simp only [eval_orientationDet, neg_neg, direction, cross]
  ring

-- Repeated first and last points are not strict turns, even if the other point is distinct.
example (p q : ℝ × ℝ) : ¬0 < eval (orientationCoords p q p) (-orientationDet) := by
  simp [eval_orientationDet, direction, cross]

-- Collinearity includes points outside the segment and does not require p and q to be distinct.
private theorem eval_orientationDet_eq_zero_of_collinear (p q r : ℝ × ℝ)
    (h : Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))) :
    eval (orientationCoords p q r) orientationDet = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p) (by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [eval_orientationDet, ha, hb]
  change -cross ((b • v + p) - p) ((a • v + p) - p) = 0
  simp [cross, smul_eq_mul]
  ring

-- Nor may an arbitrary classifier count a collinear triple as a strict right turn.
example {F : MvPolynomial (Fin 6) ℝ} (hF : ClassifiesRightTurns F) (p q r : ℝ × ℝ)
    (h : Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))) : eval (orientationCoords p q r) F ≤ 0 := by
  have hzero := eval_orientationDet_eq_zero_of_collinear p q r h
  rw [eval_orientationDet, neg_eq_zero] at hzero
  exact le_of_not_gt (fun hpos ↦ (lt_irrefl 0) (hzero ▸ (hF p q r).mp hpos))

-- The determinant has degree two, but using its positive sign tests the opposite turn.
example : ¬ClassifiesRightTurns orientationDet := by
  intro h
  have hh := (h (0, 0) (1, 0) (0, -1)).mpr (by norm_num [direction, cross])
  norm_num [eval_orientationDet, direction, cross] at hh

-- Changing from a positive-sign to a negative-sign convention cannot lower the degree.
example (F : MvPolynomial (Fin 6) ℝ) (hF : ∀ p q r : ℝ × ℝ,
    eval (orientationCoords p q r) F < 0 ↔ 0 < direction p q r) : 2 ≤ F.totalDegree := by
  have hneg : ClassifiesRightTurns (-F) := by
    intro p q r
    simpa only [map_neg, neg_pos] using hF p q r
  simpa only [totalDegree_neg] using hneg.two_le_totalDegree

-- A genuine affine score can get three signed corners right and still miss the fourth.
example : ¬ClassifiesRightTurns (X 2 - X 5 - C 1) := by
  intro h
  have hh := (h (0, 0) (-1, 0) (0, 1)).mpr (by norm_num [direction, cross])
  norm_num [orientationCoords] at hh
