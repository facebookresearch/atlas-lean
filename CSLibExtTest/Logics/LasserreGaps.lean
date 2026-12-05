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
    exact he ▸ momentMatrix_vertexMoments_posSemidef _ _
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
    exact ((momentMatrix_vertexMoments_posSemidef 1 ∅).add
      (momentMatrix_vertexMoments_posSemidef 1 {0})).smul (by norm_num : (0 : ℝ) ≤ 1/2)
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

-- Positive control for `UnconstrainedGap`, after the source's example at the end of §4.3: the
-- function equal to 1 at the origin and 0 at every other vertex of the square. Its coefficients
-- are `f_∅ = 1`, `f_{0} = f_{1} = -1` and `f_{0,1} = 1`. The moments `y_∅ = 1`,
-- `y_{0} = y_{1} = 4/5` and `y_{0,1} = 12/25` form a Gram matrix, and the relaxed value
-- `-3/25` is below the least vertex value `0`. The integer tables are scaled by 25 and 5.
private def originCoeff (I : Vertex 2) : ℤ := if I = ∅ then 1 else if I.card = 1 then -1 else 1
private def originMoment (I : Vertex 2) : ℤ := if I = ∅ then 25 else if I.card = 1 then 20 else 12
private def gramTop (I : Vertex 2) : ℤ := if I = ∅ then 5 else 4
private def gramBottom (I : Vertex 2) : ℤ := if I = {0} then 2 else if I = {1} then -2 else 0

private theorem origin_gram : ∀ I J : Vertex 2, I.card ≤ 1 → J.card ≤ 1 →
    originMoment (I ∪ J) = gramTop I * gramTop J + gramBottom I * gramBottom J := by
  decide

private theorem origin_relaxed : (∑ I : Vertex 2, originCoeff I * originMoment I) = -3 := by
  decide

private theorem origin_vertex_values : ∀ J : Vertex 2, 0 ≤ ∑ I ∈ J.powerset, originCoeff I := by
  decide

example : UnconstrainedGap 1 (fun I : Vertex 2 ↦ (originCoeff I : ℝ)) ∧
    (originCoeff Finset.univ : ℝ) ≠ 0 := by
  let y : Moments 2 := fun I ↦ (originMoment I : ℝ) / 25
  let u : Row 2 1 → ℝ := fun I ↦ (gramTop I.val : ℝ) / 5
  let v : Row 2 1 → ℝ := fun I ↦ (gramBottom I.val : ℝ) / 5
  have hgram : momentMatrix 1 y =
      Matrix.vecMulVec u (star u) + Matrix.vecMulVec v (star v) := by
    ext I J
    have h := origin_gram I.val J.val I.property J.property
    simp only [momentMatrix, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_trivial, u, v, y]
    rw [h]
    push_cast
    ring
  refine ⟨⟨fun I hI ↦ ?_, y, by simp [y, originMoment], ?_, fun J ↦ ?_⟩, ?_⟩
  · have := I.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  · rw [hgram]
    exact (Matrix.posSemidef_vecMulVec_self_star u).add (Matrix.posSemidef_vecMulVec_self_star v)
  · have hint : ((∑ I : Vertex 2, originCoeff I * originMoment I : ℤ) : ℝ) = -3 := by
      exact_mod_cast origin_relaxed
    push_cast at hint
    have hsum : (∑ I : Vertex 2, (originCoeff I : ℝ) * y I) = -3 / 25 := by
      calc (∑ I : Vertex 2, (originCoeff I : ℝ) * y I)
          = (∑ I : Vertex 2, (originCoeff I : ℝ) * (originMoment I : ℝ)) * (1 / 25) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            simp only [y]
            ring
        _ = -3 / 25 := by rw [hint]; norm_num
    have hval : (0 : ℝ) ≤ cubeValue (fun I : Vertex 2 ↦ (originCoeff I : ℝ)) J := by
      simp only [cubeValue]
      exact_mod_cast origin_vertex_values J
    rw [hsum]
    linarith
  · have h : originCoeff Finset.univ = 1 := by decide
    simp [h]

-- Cut-off regression, mirroring `badExtension`: for `f = 1 - x` on one variable, the moments
-- `y_∅ = 1` and `y_{0} = 2` give a PSD level-zero matrix and relaxed value `-1`, below both
-- vertex values `1` and `0`. Still there is no gap at level zero, because the coefficient of
-- `x` has degree `1 > 2 · 0`.
private noncomputable def slopeObjective (I : Vertex 1) : ℝ := if I = ∅ then 1 else -1
private noncomputable def farMoments (I : Vertex 1) : ℝ := if I = ∅ then 1 else 2

example : (momentMatrix 0 farMoments).PosSemidef ∧
    (∀ J, (∑ I, slopeObjective I * farMoments I) < cubeValue slopeObjective J) ∧
    ¬ UnconstrainedGap 0 slopeObjective := by
  have hall : (Finset.univ : Finset (Vertex 1)) = {∅, {0}} := by decide
  refine ⟨?_, fun J ↦ ?_, ?_⟩
  · have he : momentMatrix 0 farMoments = momentMatrix 0 (vertexMoments (∅ : Vertex 1)) := by
      ext I J
      have hi : I.val = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp I.property)
      have hj : J.val = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp J.property)
      simp [momentMatrix, hi, hj, vertexMoments, farMoments]
    exact he ▸ momentMatrix_vertexMoments_posSemidef _ _
  · rcases oneCases J with rfl | rfl
    · rw [hall]; norm_num [cubeValue, slopeObjective, farMoments]
    · have hp : ({0} : Vertex 1).powerset = {∅, {0}} := by decide
      rw [hall]; norm_num [cubeValue, slopeObjective, farMoments, hp]
  · rintro ⟨hdeg, -⟩
    have h := hdeg {0} (by decide)
    norm_num [slopeObjective] at h
