/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LasserreGaps

open Cslib.Logic.LasserreGaps

-- Off-diagonal moment entries see both row variables. Intersection or one row alone
-- misses the degree-two moment even when all degree-zero/one entries agree.
private def crossMoment (I : Vertex 2) : ℝ := if I.card = 2 then 7 else 0
private def row (i : Fin 2) : Row 2 1 := ⟨{i}, by simp⟩
example : momentMatrix 1 crossMoment (row 0) (row 1) = 7 := by
  change (if (({0} : Vertex 2) ∪ {1}).card = 2 then (7 : ℝ) else 0) = 7
  rw [ite_eq_left (by decide)]

private noncomputable def cost : Affine 1 := ⟨0, fun _ ↦ 1⟩
private noncomputable def cut : Affine 1 := ⟨-(1/4), fun _ ↦ 1⟩
private theorem oneCases (I : Vertex 1) : I = ∅ ∨ I = {0} :=
  (by decide : ∀ I : Vertex 1, I = ∅ ∨ I = {0}) I

-- Minimize x subject to x ≥ 1/4. The only feasible vertex is 1. Half the weight
-- on each vertex has objective 1/2; the reciprocal sum is -8 + 8/3 ≤ 0.
example : WeightCriterion cost (fun _ : Fin 1 ↦ cut) := by
  have hall : (Finset.univ : Finset (Vertex 1)) = {∅, {0}} := by decide
  refine ⟨fun _ ↦ 1/2, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · rw [hall]; norm_num
  · intro j
    constructor
    · refine ⟨∅, by norm_num [cut, Affine.value], ?_⟩
      intro I hI
      rcases oneCases I with rfl | rfl
      · contradiction
      · norm_num [cut, Affine.value]
    · rw [hall]; norm_num [cut, Affine.value]
  · intro I hI
    have h := hI 0
    rcases oneCases I with rfl | rfl
    · norm_num [cut, Affine.value] at h
    · rw [hall]; norm_num [cost, Affine.value]

-- With no constraints, level zero sees only the empty moment. The following extension is
-- PSD there and would read as objective −1, although the two Boolean costs are 0 and 1.
private noncomputable def badExtension (I : Vertex 1) : ℝ := if I = ∅ then 1 else -1
private abbrev noCuts : Fin 0 → Affine 1 := Fin.elim0

example : ConstrainedFeasible 0 noCuts badExtension ∧ cost.shift badExtension ∅ = -1 ∧
    ¬ LinearGap 0 cost noCuts := by
  refine ⟨⟨by simp [badExtension], ?_, fun j ↦ j.elim0⟩, ?_, ?_⟩
  · change (momentMatrix 0 badExtension).PosSemidef
    have he : momentMatrix 0 badExtension = momentMatrix 0 (vertexMoments (∅ : Vertex 1)) := by
      ext I J
      have hi : I.val = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp I.property)
      have hj : J.val = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp J.property)
      simp [momentMatrix, hi, hj, vertexMoments, badExtension]
    exact he ▸ momentMatrix_vertexMoments _ _
  · norm_num [cost, Affine.shift, badExtension, Fin.sum_univ_one]
  · intro h
    have hz := h.1 rfl rfl 0
    norm_num [cost] at hz

-- In contrast, with x ≥ 1/2 the level-zero relaxation includes singleton moments. The
-- average of the two vertex evaluations has PSD moment matrix and zero localizing matrix.
private noncomputable def halfCut : Affine 1 := ⟨-(1/2), fun _ ↦ 1⟩
private noncomputable def mid (I : Vertex 1) : ℝ :=
  (1/2 : ℝ) * (vertexMoments ∅ I + vertexMoments {0} I)

private theorem midFeasible : ConstrainedFeasible 0 (fun _ : Fin 1 ↦ halfCut) mid := by
  refine ⟨by norm_num [mid, vertexMoments], ?_, ?_⟩
  · change (momentMatrix 1 mid).PosSemidef
    have he : momentMatrix 1 mid = (1/2 : ℝ) •
        (momentMatrix 1 (vertexMoments (∅ : Vertex 1)) + momentMatrix 1 (vertexMoments {0})) := rfl
    rw [he]
    exact ((momentMatrix_vertexMoments 1 ∅).add (momentMatrix_vertexMoments 1 {0})).smul
      (by norm_num : (0 : ℝ) ≤ 1/2)
  · intro j
    have he : momentMatrix 0 (halfCut.shift mid) = 0 := by
      ext I J
      have hi := Finset.card_eq_zero.mp (Nat.le_zero.mp I.property)
      have hj := Finset.card_eq_zero.mp (Nat.le_zero.mp J.property)
      norm_num [momentMatrix, hi, hj, Affine.shift, halfCut, mid, vertexMoments, Fin.sum_univ_one]
    rw [he]
    exact Matrix.PosSemidef.zero

example : LinearGap 0 cost (fun _ : Fin 1 ↦ halfCut) := by
  refine ⟨by simp, ⟨{0}, fun _ ↦ by norm_num [halfCut, Affine.value]⟩, mid, midFeasible, ?_⟩
  intro I hi
  have h := hi 0
  rcases oneCases I with rfl | rfl
  · norm_num [halfCut, Affine.value] at h
  · norm_num [cost, Affine.value, Affine.shift, mid, vertexMoments, Fin.sum_univ_one]

-- At the midpoint the two signed weights for x ≥ 1/2 are -1/4 and 1/4. Their
-- reciprocals sum to exactly zero: Theorem 6 allows equality in (18).
private theorem midpoint_reciprocal_sum :
    (∑ I : Vertex 1, (halfCut.value I * (1/2 : ℝ))⁻¹) = 0 := by
  have hall : (Finset.univ : Finset (Vertex 1)) = {∅, {0}} := by decide
  rw [hall]; norm_num [halfCut, Affine.value]

example : WeightCriterion cost (fun _ : Fin 1 ↦ halfCut) := by
  have hall : (Finset.univ : Finset (Vertex 1)) = {∅, {0}} := by decide
  refine ⟨fun _ ↦ 1/2, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · rw [hall]; norm_num
  · intro j
    constructor
    · refine ⟨∅, by norm_num [halfCut, Affine.value], ?_⟩
      intro I hI
      rcases oneCases I with rfl | rfl
      · contradiction
      · norm_num [halfCut, Affine.value]
    · exact midpoint_reciprocal_sum.le
  · intro I hI
    have h := hI 0
    rcases oneCases I with rfl | rfl
    · norm_num [halfCut, Affine.value] at h
    · rw [hall]; norm_num [cost, Affine.value]

-- x ≥ 1 cuts off just the zero vertex, but is exactly tight at 1, hence is not SVC.
example : ¬ SingleVertexCutting (⟨-1, fun _ ↦ 1⟩ : Affine 1) := by
  rintro ⟨K, hK, hpos⟩
  rcases oneCases K with rfl | rfl
  · have h := hpos {0} (by decide)
    norm_num [Affine.value] at h
  · norm_num [Affine.value] at hK

-- For a true coordinate the affine shift contributes both its intercept and its slope;
-- the repeated variable in the shifted monomial is not a second independent coordinate.
example : cut.shift (vertexMoments ({0} : Vertex 1)) {0} = 3/4 := by
  rw [Affine.shift_vertexMoments]
  norm_num [cut, Affine.value, vertexMoments]
