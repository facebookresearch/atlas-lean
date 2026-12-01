/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.WirtingerDeterminant

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.WirtingerDeterminant

open scoped _root_.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (I : V →ₗᵢ[ℝ] V)

-- The inequality, for any linear isometry and any orthonormal family.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → V} (he : Orthonormal ℝ e) :
    (Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ).det ≤ 1 :=
  he.det_inner_map_apply_le_one I

-- The bound on the absolute value, for any linear isometry and any orthonormal family.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → V} (he : Orthonormal ℝ e) :
    |(Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ).det| ≤ 1 :=
  he.abs_det_inner_map_apply_le_one I

-- For the identity isometry the matrix is the identity, and the bound is attained.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → V} (he : Orthonormal ℝ e) :
    (Matrix.of fun i j => ⟪(LinearIsometry.id : V →ₗᵢ[ℝ] V) (e i), e j⟫_ℝ).det = 1 := by
  have : (Matrix.of fun i j => ⟪(LinearIsometry.id : V →ₗᵢ[ℝ] V) (e i), e j⟫_ℝ) = 1 := by
    simpa [Matrix.gram] using Matrix.gram_eq_one_iff_orthonormal.mpr he
  rw [this, Matrix.det_one]

variable (hI : ∀ v, I (I v) = -v)

include hI

-- The empty family spans the zero subspace, which is complex: the determinant is `1`.
example : (Matrix.of fun i j : Fin 0 => ⟪I (Fin.elim0 i), Fin.elim0 j⟫_ℝ).det = 1 :=
  (Orthonormal.det_inner_map_apply_eq_one_iff (e := (Fin.elim0 : Fin 0 → V))
    ⟨fun i => i.elim0, fun i => i.elim0⟩ I hI).mpr fun i => i.elim0

/-- If `I` is a linear isometry with `I (I v) = -v` for all `v`, then `v` and `I v` are
orthogonal. -/
theorem inner_self_map_eq_zero (v : V) : ⟪v, I v⟫_ℝ = 0 := by
  have h := I.inner_map_map v (I v)
  rw [hI v, inner_neg_right, real_inner_comm] at h
  linarith

/-- If `I` is a linear isometry with `I (I v) = -v` for all `v`, then for a unit vector `v` the
pair `(v, I v)` is orthonormal. -/
theorem orthonormal_pair {v : V} (hv : ‖v‖ = 1) : Orthonormal ℝ ![v, I v] := by
  rw [orthonormal_iff_ite]
  intro i j
  have h0 := inner_self_map_eq_zero I hI v
  fin_cases i <;> fin_cases j <;>
    simp [hv, I.norm_map, h0, real_inner_comm v (I v)]

-- A complex line `span {v, I v}` realises equality.
example {v : V} (hv : ‖v‖ = 1) :
    (Matrix.of fun i j => ⟪I (![v, I v] i), ![v, I v] j⟫_ℝ).det = 1 := by
  rw [(orthonormal_pair I hI hv).det_inner_map_apply_eq_one_iff I hI]
  intro i
  fin_cases i
  · exact Submodule.subset_span ⟨1, rfl⟩
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hI]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)

-- A real line `span {v}` is not a complex subspace: the determinant is `⟪I v, v⟫ = 0`.
example {v : V} : (Matrix.of fun i j : Fin 1 => ⟪I (![v] i), ![v] j⟫_ℝ).det = 0 := by
  rw [Matrix.det_unique]
  simp [real_inner_comm, inner_self_map_eq_zero I hI]

-- The equality case in terms of the span.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → V} (he : Orthonormal ℝ e) :
    (Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ).det = 1 ↔
      (Submodule.span ℝ (Set.range e)).map I.toLinearMap ≤ Submodule.span ℝ (Set.range e) :=
  he.det_inner_map_apply_eq_one_iff_map_le I hI

end MathlibExtTest.Analysis.InnerProductSpace.WirtingerDeterminant
