/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.VarifoldCurveDistance

/-! # Tests for oriented varifold distance -/

open OrientedVarifold Metric

private def unitT : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
private def sample (p : ℝ × sphere (0 : ℝ) 1) : ℝ := p.2.val

private lemma density_one (f : ℝ × sphere (0 : ℝ) 1 → ℝ) (x : ℝ) :
    density f x 1 = f (x, unitT) := density_unit f x unitT

-- The unit interval has positive length; an odd tangent test changes sign on reversal.
example : arcIntegral id 0 1 sample = 1 := by
  simp [arcIntegral, density_one, sample, unitT]

example : arcIntegral (fun s : ℝ => 1 - s) 0 1 sample = -1 := by
  change arcIntegral (id ∘ fun s : ℝ => 1 - s) 0 1 sample = _
  rw [arcIntegral_reverse id 0 1 1 (fun _ _ => differentiableAt_id)]
  simp [arcIntegral, density_one, sample, unitT]

-- An even test sees length, not signed displacement.
example : arcIntegral (fun s : ℝ => 1 - s) 0 1 (fun _ => (1 : ℝ)) = 1 := by
  change arcIntegral (id ∘ fun s : ℝ => 1 - s) 0 1 (fun _ => (1 : ℝ)) = _
  rw [arcIntegral_reverse id 0 1 1 (fun _ _ => differentiableAt_id)]
  simp [arcIntegral, density_one]

-- At one position the self-kernel is one but the opposite tangent gives exp(-4).
example : gaussianKernel 1 1 ((0 : ℝ), unitT) (0, -unitT) = Real.exp (-4) := by
  norm_num [gaussianKernel, unitT, Real.norm_eq_abs]

-- Zero speed has zero mass, even at different positions.
example : gaussianDistance 1 1 0 1 (fun _ : ℝ => (3 : ℝ)) (fun _ => 8) = 0 := by
  simp [gaussianDistance, arcIntegral, density]

-- Reversing only integration limits is not a geometric orientation change.
example : arcIntegral (id : ℝ → ℝ) 1 0 (fun _ => (1 : ℝ)) = -1 := by
  simp [arcIntegral, density_one]

-- A zero spatial bandwidth loses all spatial separation under real division by zero.
example : gaussianKernel 0 1 ((0 : ℝ), unitT) (3, unitT) = 1 := by simp [gaussianKernel]

-- One directed segment from 0 to 2 puts mass 2 at midpoint 1 with positive tangent.
example : polygonalAtoms (fun _ : Unit => (0 : ℝ)) (fun _ => 2) =
    Finsupp.single (1, unitT) 2 := by
  norm_num [polygonalAtoms, direction, unitT, NormedSpace.normalize, Real.norm_eq_abs]

-- Additivity applies to disconnected images carrying opposite orientations.
open MeasureTheory Set in
example : liftedLength (Icc (0 : ℝ) 1 ∪ Icc 2 3)
      ((Icc (0 : ℝ) 1).piecewise (fun _ => unitT) (fun _ => -unitT)) =
    liftedLength (Icc 0 1) (fun _ => unitT) + liftedLength (Icc 2 3) (fun _ => -unitT) := by
  apply liftedLength_union measurableSet_Icc measurableSet_Icc _ measurable_const measurable_const
  have h : Icc (0 : ℝ) 1 ∩ Icc 2 3 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (hx.2.1.trans hx.1.2)
  simp [h]
