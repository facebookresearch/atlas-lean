/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# The base point of a based simplex of positive degree

For `n : ℕ`, the vertex `0` of `Δ[n + 1]` lies in the boundary `∂Δ[n + 1]`, and a based
`(n + 1)`-simplex `s : X.PtSimplex (n + 1) x` sends it to `x`. This is read off from the relative
boundary equation `s.comm : ∂Δ[n + 1].ι ≫ s.map = const ⟨x, _⟩ ≫ (ofSimplex x).ι` at that vertex.
Degree `0` is excluded: `∂Δ[0]` is empty and imposes no condition.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

/-- The vertex `0` of `Δ[n + 1]` lies in the boundary `∂Δ[n + 1]`. -/
lemma vertex_zero_mem_boundary (n : ℕ) :
    stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2)) ∈ (boundary.{u} (n + 1)).obj (op ⦋0⦌) := by
  rw [mem_boundary_iff_notMem_range]
  refine ⟨Fin.last (n + 1), ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  exact (Fin.last_pos.ne' : Fin.last (n + 1) ≠ 0) hi.symm

/-- The constant endomorphism of `⦋0⦌` is the identity. -/
lemma simplexCategory_const_zero_zero : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))

/-- A based `(n + 1)`-simplex sends the boundary vertex `0` to its base point. -/
lemma PtSimplex.map_app_vertex_zero {n : ℕ} {X : SSet.{u}} {x : X _⦋0⦌}
    (s : X.PtSimplex (n + 1) x) :
    s.map.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have hcomm : (boundary (n + 1)).ι ≫ s.map = SSet.const x :=
    s.comm.trans (const_comp _ _)
  have h : s.map.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x :=
    congr_arg (fun g ↦ g.app (Opposite.op ⦋0⦌) ⟨_, vertex_zero_mem_boundary n⟩) hcomm
  rw [simplexCategory_const_zero_zero, op_id, X.map_id] at h
  exact h

end SSet
