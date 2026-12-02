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
