/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.SVDImageClosedUnitBall
import Mathlib.Analysis.InnerProductSpace.PiL2

open InnerProductSpace Metric

namespace MathlibExtTest.Analysis.InnerProductSpace.SVDImageClosedUnitBall

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev b := EuclideanSpace.basisFun (Fin 2) ℝ

private noncomputable abbrev T : ℝ →ₗ[ℝ] Plane := (2 : ℝ) • (rankOne ℝ (b 0) 1).toLinearMap

private theorem segment_criterion (y : Plane) :
    y ∈ T '' closedBall 0 1 ↔ y ∈ T.range ∧ (inner ℝ (b 0) y / 2) ^ 2 ≤ 1 := by
  have he : Orthonormal ℝ (fun _ : Unit ↦ (1 : ℝ)) := orthonormal_subsingleton_iff.mpr (by simp)
  have hf : Orthonormal ℝ (fun _ : Unit ↦ b 0) := orthonormal_subsingleton_iff.mpr (by simp)
  simpa using T.mem_image_closedUnitBall_iff_of_singular_expansion (s := fun _ : Unit ↦ 2)
    (by norm_num) he hf (by intro x; simp [T, smul_smul]) y

-- At the endpoint of the segment the quadratic inequality is an equality, and the point is in it.
example : (2 : ℝ) • b 0 ∈ T '' closedBall 0 1 := by
  apply (segment_criterion _).mpr
  exact ⟨⟨1, by simp [T]⟩, by norm_num [inner_smul_right, b.inner_eq_ite]⟩

-- The other coordinate axis has zero first coordinate, but its unit vector is outside the range.
example : b 1 ∉ T '' closedBall 0 1 := by
  intro hy
  obtain ⟨x, hx⟩ := ((segment_criterion _).mp hy).1
  have h := congrArg (inner ℝ (b 1)) hx
  change inner ℝ (b 1) ((2 : ℝ) • (inner ℝ (1 : ℝ) x • b 0)) = inner ℝ (b 1) (b 1) at h
  rw [inner_smul_right, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite] at h
  norm_num at h

end MathlibExtTest.Analysis.InnerProductSpace.SVDImageClosedUnitBall
