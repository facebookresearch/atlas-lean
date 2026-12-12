/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.LinearAlgebra.Matrix.PosSemidefCone

@[expose] public section

open _root_.Matrix MathlibExt.LinearAlgebra.Matrix.PosSemidefCone

namespace MathlibExtTest.LinearAlgebra.Matrix.PosSemidefCone

/-- The all-ones `2 × 2` matrix, a symmetric matrix of rank one. -/
private def ones : symmetricMatrices (Fin 2) :=
  ⟨!![1, 1; 1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The symmetric matrix `diag (1, -1)`. -/
private def signs : symmetricMatrices (Fin 2) :=
  ⟨!![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private theorem ones_mem : ones ∈ posSemidefCone (Fin 2) := by
  rw [mem_posSemidefCone_iff]
  intro v
  have : v ⬝ᵥ ones.1 *ᵥ v = (v 0 + v 1) ^ 2 := by
    simp [ones, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [this]
  positivity

/-- The rank-one matrix of all ones is positive semidefinite but lies on the boundary of the cone:
it is not an interior point, because it is not positive definite. -/
example : ones ∈ posSemidefCone (Fin 2) ∧ ones ∉ interior (posSemidefCone (Fin 2)) := by
  refine ⟨ones_mem, ?_⟩
  rw [interior_posSemidefCone, mem_posDefSet_iff]
  intro h
  have := h ![1, -1] (by simp [funext_iff, Fin.forall_fin_two])
  simp [ones, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at this

/-- The identity matrix is an interior point of the cone. -/
example : (⟨1, Matrix.transpose_one⟩ : symmetricMatrices (Fin 3)) ∈
    interior (posSemidefCone (Fin 3)) := by
  rw [interior_posSemidefCone]
  exact Matrix.PosDef.one

/-- For `0 × 0` matrices positive definiteness is vacuous, so the interior of the cone is the
whole one-point space. -/
example (X : symmetricMatrices (Fin 0)) : X ∈ interior (posSemidefCone (Fin 0)) := by
  rw [interior_posSemidefCone, mem_posDefSet_iff]
  intro v hv
  exact absurd (funext fun i => i.elim0) hv

/-- `diag (1, -1)` is not positive semidefinite, and the rank-one matrix `e₁ e₁ᵀ` in the cone
pairs negatively with it. -/
example : signs ∉ posSemidefCone (Fin 2) := by
  rw [mem_posSemidefCone_iff]
  intro h
  have := h ![0, 1]
  simp [signs, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at this
  norm_num at this

/-- By self-duality, `diag (1, -1)` is therefore not in the dual cone either. -/
example : signs ∉ (PointedCone.dual (traceForm (Fin 2)) (posSemidefCone (Fin 2)) :
    Set (symmetricMatrices (Fin 2))) := by
  rw [dual_posSemidefCone, mem_posSemidefCone_iff]
  intro h
  have := h ![0, 1]
  simp [signs, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at this
  norm_num at this

/-- The dual cone of the set `{ones}` directly from the definition: `diag (1, -1)` pairs with the
all-ones matrix to `tr (ones * diag (1, -1)) = 0 ≥ 0`, so it is in the dual of `{ones}`, although
it is not positive semidefinite. -/
example :
    signs ∈ (PointedCone.dual (traceForm (Fin 2)) {ones} : Set (symmetricMatrices (Fin 2))) := by
  intro X hX
  rw [Set.mem_singleton_iff] at hX
  subst hX
  simp [traceForm, ones, signs, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- The trace pairing of the all-ones matrix with `-ones` is negative, so `-ones` is not in the
dual of `{ones}`. -/
example : -ones ∉ (PointedCone.dual (traceForm (Fin 2)) {ones} :
    Set (symmetricMatrices (Fin 2))) := by
  intro h
  have := h (Set.mem_singleton ones)
  simp [traceForm, ones, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- The cone is pointed: the zero matrix is the only one in the cone whose negative is too. -/
example (X : symmetricMatrices (Fin 2)) (h : X ∈ posSemidefCone (Fin 2))
    (h' : -X ∈ posSemidefCone (Fin 2)) : X = 0 :=
  eq_zero_of_mem_of_neg_mem h h'

/-- The trace pairing of two positive semidefinite matrices is nonnegative. -/
example : 0 ≤ (ones.1 * ones.1).trace := trace_mul_nonneg ones_mem ones_mem

end MathlibExtTest.LinearAlgebra.Matrix.PosSemidefCone
