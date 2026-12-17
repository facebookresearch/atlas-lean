/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Geometry.Hyperbolic.KleinianGroup

/-! # Regression tests for the upper half-space formula and Kleinian limit set -/

noncomputable section

open MathlibExt.Hyperbolic MathlibExt.Hyperbolic.KleinianGroup
open scoped MatrixGroups NNReal

namespace MathlibExtTest.KleinianGroup

private def translation : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

-- A horizontal translation moves the complex coordinate and preserves positive height.
example (x : UpperHalfSpace3) :
    (upperHalfSpaceImage translation x).1 = x.1 + 1 ∧
    (upperHalfSpaceImage translation x).2 = x.2 := by
  constructor
  · simp [upperHalfSpaceImage, denominator, translation, Complex.normSq_one]
  · apply Subtype.ext
    simp [upperHalfSpaceImage, denominator, translation, Complex.normSq_one]

private theorem center_fixes (A : SL(2, ℂ)) (hA : A ∈ Subgroup.center SL(2, ℂ))
    (x : UpperHalfSpace3) : upperHalfSpaceImage A x = x := by
  obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr' : r ^ 2 = (1 : ℂ) ^ 2 := by simpa using hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr' with rfl | rfl <;>
    apply Prod.ext <;>
    simp [upperHalfSpaceImage, denominator, ← h, Matrix.scalar_apply, Complex.normSq_one]

private def trivial : KleinianGroup := ⟨⊥, inferInstance⟩

-- The orbit closure of the trivial group cannot contain finite boundary points or infinity.
example (x : UpperHalfSpace3) : trivial.limitSetAt x = ∅ := by
  have hsub : Set.range (fun A :
      {A : SL(2, ℂ) // QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) A ∈ trivial.val} ↦
      interiorPoint (upperHalfSpaceImage A.val x)) ⊆ {interiorPoint x} := by
    rintro _ ⟨A, rfl⟩
    have h1 : ((A.val : SL(2, ℂ)) : PSL(2, ℂ)) = 1 := Subgroup.mem_bot.mp A.prop
    change interiorPoint (upperHalfSpaceImage A.val x) ∈ ({interiorPoint x} : Set _)
    rw [center_fixes A.val ((QuotientGroup.eq_one_iff A.val).mp h1)]
    exact Set.mem_singleton _
  ext z
  simp only [limitSetAt, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hz
  have h := Set.mem_singleton_iff.mp (closure_minimal hsub isClosed_singleton hz)
  cases z using OnePoint.rec with
  | infty =>
    rw [idealBoundary, OnePoint.map_infty] at h
    exact OnePoint.coe_ne_infty (x.1, (⟨x.2.val, x.2.prop.le⟩ : ℝ≥0)) h.symm
  | coe z =>
    change OnePoint.some (z, (0 : ℝ≥0)) = interiorPoint x at h
    rw [interiorPoint, OnePoint.some_eq_iff] at h
    exact x.2.prop.ne' (congrArg (fun p : ℂ × ℝ≥0 ↦ (p.2 : ℝ)) h).symm

end MathlibExtTest.KleinianGroup
