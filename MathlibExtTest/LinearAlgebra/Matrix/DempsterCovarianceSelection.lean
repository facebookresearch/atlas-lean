/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DempsterCovarianceSelection
import MathlibExt.LinearAlgebra.Matrix.SylvesterCriterion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covariance completion on a three-vertex path

The correlations on the two edges are both `1 / 2`. Completing the missing correlation
with their product `1 / 4`, not with zero, uniquely maximizes the determinant. It is the
inverse of the maximizing completion that has zeros at the missing positions.
-/

namespace MathlibExtTest.CovarianceSelection

open Matrix

/- The specified entries: the diagonal and both orientations of the path `0 — 1 — 2`. -/
private def pathMask : Set (Fin 3 × Fin 3) := {(0, 2), (2, 0)}ᶜ

/- A unit-diagonal completion with common edge correlation `1 / 2` and free corner `x`. -/
private noncomputable def pathMatrix (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1 / 2, x; 1 / 2, 1, 1 / 2; x, 1 / 2, 1]

private theorem missing_iff (i j : Fin 3) :
    (i, j) ∉ pathMask ↔ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  simp only [pathMask, Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]

private theorem pathMatrix_agrees (x : ℝ) (i j : Fin 3) (h : (i, j) ∈ pathMask) :
    pathMatrix x i j = pathMatrix 0 i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | simp [pathMask] at h

/- Symmetry ties the two missing entries together. Thus the single real parameter covers
all symmetric completions, not just a chosen set of candidate matrices. -/
private theorem eq_pathMatrix_of_agrees {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (h : ∀ i j, (i, j) ∈ pathMask → A i j = pathMatrix 0 i j) :
    A = pathMatrix (A 0 2) := by
  ext i j
  by_cases hij : (i, j) ∈ pathMask
  · exact (h i j hij).trans (pathMatrix_agrees _ i j hij).symm
  · rcases (missing_iff i j).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · change A 2 0 = A 0 2
      simpa only [star_trivial] using hA.apply 0 2

private theorem pathMatrix_det (x : ℝ) : (pathMatrix x).det = 9 / 16 - (x - 1 / 4) ^ 2 := by
  simp [pathMatrix, det_fin_three]
  ring

/- The first two nonempty leading minors are `1` and `3 / 4`, independent of the corner. -/
private theorem pathMatrix_posDef_iff (x : ℝ) : (pathMatrix x).PosDef ↔ 0 < (pathMatrix x).det := by
  constructor
  · exact fun h => h.det_pos
  · intro hd
    have hH : (pathMatrix x).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pathMatrix]
    apply (posDef_iff_leadingPrincipalMinors_pos 3 _ hH).mpr
    intro k hk
    interval_cases k
    · simp [det_fin_zero]
    · rw [det_fin_one]; exact zero_lt_one
    · rw [det_fin_two]; change (0 : ℝ) < 1 * 1 - 1 / 2 * (1 / 2); norm_num
    · rwa [leadingPrincipalSubmatrix_self]

private theorem zeroFill_posDef : (pathMatrix 0).PosDef := by
  rw [pathMatrix_posDef_iff, pathMatrix_det]; norm_num

private theorem quarterFill_posDef : (pathMatrix (1 / 4)).PosDef := by
  rw [pathMatrix_posDef_iff, pathMatrix_det]; norm_num

/- Every other symmetric completion, even without a definiteness assumption, has strictly
smaller determinant. -/
private theorem det_lt_quarterFill {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (h : ∀ i j, (i, j) ∈ pathMask → A i j = pathMatrix 0 i j) (hne : A ≠ pathMatrix (1 / 4)) :
    A.det < (pathMatrix (1 / 4)).det := by
  have heq := eq_pathMatrix_of_agrees hA h
  have hx : A 0 2 ≠ 1 / 4 := fun hx => hne (heq.trans (congrArg pathMatrix hx))
  calc
    A.det = (pathMatrix (A 0 2)).det := congrArg Matrix.det heq
    _ < (pathMatrix (1 / 4)).det := by
      rw [pathMatrix_det, pathMatrix_det]
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx)]

private theorem logDet_le_quarterFill {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    (h : ∀ i j, (i, j) ∈ pathMask → A i j = pathMatrix 0 i j) :
    Real.log A.det ≤ Real.log (pathMatrix (1 / 4)).det := by
  rcases eq_or_ne A (pathMatrix (1 / 4)) with rfl | hne
  · exact le_rfl
  · exact (Real.log_lt_log hA.det_pos (det_lt_quarterFill hA.isHermitian h hne)).le

/- At each missing position the signed cofactor is `1 / 4 - x`. -/
private theorem pathMatrix_inv_missing (x : ℝ) (i j : Fin 3) (h : (i, j) ∉ pathMask) :
    (pathMatrix x)⁻¹ i j = (pathMatrix x).det⁻¹ * (1 / 4 - x) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_fin_three]
  rcases (missing_iff i j).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    congr 1 <;> simp [pathMatrix] <;> ring

private theorem quarterFill_inv_missing (i j : Fin 3) (h : (i, j) ∉ pathMask) :
    (pathMatrix (1 / 4))⁻¹ i j = 0 := by
  simp [pathMatrix_inv_missing _ i j h]

private theorem zeroFill_inv_corner : (pathMatrix 0)⁻¹ 0 2 = 1 / 2 := by
  rw [pathMatrix_inv_missing _ 0 2 (by simp [pathMask]), pathMatrix_det]
  norm_num

/- Zero-filling is feasible but suboptimal. The maximizing covariance has a nonzero corner,
whereas the zero-filled covariance has a nonzero inverse corner. -/
example : (pathMatrix 0).det < (pathMatrix (1 / 4)).det ∧
    pathMatrix (1 / 4) 0 2 ≠ 0 ∧ (pathMatrix 0)⁻¹ 0 2 ≠ 0 := by
  rw [pathMatrix_det, pathMatrix_det, zeroFill_inv_corner]
  norm_num [pathMatrix]

/- With no entry fixed, even positive definite `1 × 1` completions have unbounded determinant. -/
example (t : ℝ) : ∃ A : Matrix (Fin 1) (Fin 1) ℝ, A.PosDef ∧ t < A.det := by
  refine ⟨diagonal (fun _ => max t 0 + 1), .diagonal (fun _ => ?_), ?_⟩
  · linarith [le_max_right t 0]
  · rw [det_fin_one, diagonal_apply_eq]; linarith [le_max_left t 0]

-- Applying the inverse criterion recovers the nonzero completion without a determinant search.
example :
    let S := {A : Matrix (Fin 3) (Fin 3) ℝ | A.PosDef ∧
      ∀ i j, (i, j) ∈ pathMask → A i j = pathMatrix 0 i j}
    IsMaxOn (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Real.log A.det) S (pathMatrix (1 / 4)) ∧
      ¬ IsMaxOn (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Real.log A.det) S (pathMatrix 0) := by
  dsimp only
  have hd (i : Fin 3) : (i, i) ∈ pathMask := by fin_cases i <;> simp [pathMask]
  have hs (i j : Fin 3) : (i, j) ∈ pathMask → (j, i) ∈ pathMask := by
    fin_cases i <;> fin_cases j <;> simp [pathMask]
  have h := (Matrix.dempster_covariance_selection pathMask (pathMatrix 0) hd hs
    ⟨pathMatrix 0, zeroFill_posDef, pathMatrix_agrees 0⟩).2
  refine ⟨(h _ ⟨quarterFill_posDef, pathMatrix_agrees _⟩).mpr quarterFill_inv_missing, ?_⟩
  intro hm
  have hz := (h _ ⟨zeroFill_posDef, pathMatrix_agrees _⟩).mp hm 0 2 (by simp [pathMask])
  rw [zeroFill_inv_corner] at hz
  norm_num at hz

end MathlibExtTest.CovarianceSelection
