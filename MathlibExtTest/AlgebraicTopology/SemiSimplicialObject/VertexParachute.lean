/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.VertexParachute
import Mathlib.Tactic

/-! Check the actual face identifications and first-homology coordinates, not just ranks. -/

open CategoryTheory CategoryTheory.Limits VertexParachute Opposite
open scoped Simplicial
noncomputable section
namespace VertexParachuteTest

private abbrev Z := ModuleCat.of ℤ ℤ

-- Every vertex has the same image. The sides 01 and 02 do not.
example : (∀ a b : ⦋0⦌ₛ ⟶ ⦋2⦌ₛ, (project 2).app _ a = (project 2).app _ b) ∧
    (project 2).app (op ⦋1⦌ₛ) (edge (by decide : (0 : Fin 3) < 1)) ≠
      (project 2).app _ (edge (by decide : (0 : Fin 3) < 2)) := by
  refine ⟨fun a b ↦ (project_eq_iff a b).mpr (Or.inl rfl), fun eq ↦ ?_⟩
  have ne := ((project_eq_iff ..).mp eq).resolve_left (by decide)
  have e := congrArg (fun f : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ ↦ SemiSimplexCategory.homEquiv f 1) ne
  rw [(edge_vertices (by decide : (0 : Fin 3) < 1)).2,
    (edge_vertices (by decide : (0 : Fin 3) < 2)).2] at e
  exact absurd e (by decide)

-- The two-simplex kills precisely one independent combination of the three loops.
example : ∃ e : ((chains Z 2).homology 1 : Type) ≃ₗ[ℤ] ℤ × ℤ,
    e (edgeClass Z (by decide : (0 : Fin 3) < 1) 1) = (1, 0) ∧
    e (edgeClass Z (by decide : (0 : Fin 3) < 2) 1) = (0, 1) ∧
    e (edgeClass Z (by decide : (1 : Fin 3) < 2) 1) = (-1, 1) := triangle.2.2

-- In a tetrahedron the edge 13 does not touch the distinguished vertex. Its class
-- involves two different basis coordinates, and it survives even with the 3-cell present.
example : integral 3 (edgeClass Z (by decide : (1 : Fin 4) < 3) 1) = ![-1, 0, 1] := by
  rw [integral_edge (by decide : (1 : Fin 4) < 3)]
  funext j; fin_cases j <;> decide

-- A single vertex produces no loops; a single edge, after joining its endpoints, does.
example : Subsingleton ((chains Z 0).homology 1) := (integral 0).injective.subsingleton
example : integral 1 (edgeClass Z (by decide : (0 : Fin 2) < 1) 1) 0 = 1 := by
  rw [integral_edge (by decide : (0 : Fin 2) < 1)]; decide

end VertexParachuteTest
