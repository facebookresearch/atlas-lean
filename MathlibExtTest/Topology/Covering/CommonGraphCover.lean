/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.CommonGraphCover
import Mathlib.Tactic

noncomputable section
open ForkCover Set Function

namespace ForkCoverTest

-- The cover of the theta graph exchanges its labels on the edge 1--2.
private lemma crossing : sharedGraph.Adj (1, false) (2, true) := by
  rw [shared_adj, base_adj]; decide

example : ¬sharedGraph.Adj (1, false) (2, false) := by rw [shared_adj, base_adj]; decide

-- Follow the *other* projection on that same lifted edge at arbitrary time.
example (t : unitInterval) :
    (projection true (sharedEdge crossing t)).val =
      (1 - t.val) • Pi.single (0 : Fin 8) (1 : ℝ) + t.val • Pi.single (2 : Fin 8) (1 : ℝ) := by
  rw [on_edge, (vertex_map_table _).2, (vertex_map_table _).2]; rfl

-- Starting at opposite ends of the two upper arms gives the same parametrized dumbbell edge.
private lemma firstArm : sharedGraph.Adj (0, false) (4, false) := by
  rw [shared_adj, base_adj]; decide
private lemma reverseArm : sharedGraph.Adj (1, false) (7, false) := by
  rw [shared_adj, base_adj]; decide
example (t : unitInterval) : projection true (sharedEdge firstArm t) =
    projection true (sharedEdge reverseArm t) := by
  apply Subtype.ext; rw [on_edge, on_edge]
  simp only [(vertex_map_table _).2]; rfl

-- Sheets identified above the dumbbell need not be identified above the theta graph.
example : projection true (sharedVertex (0, false)) = projection true (sharedVertex (1, false)) ∧
    projection false (sharedVertex (0, false)) ≠ projection false (sharedVertex (1, false)) := by
  simp only [on_vertex, (vertex_map_table _).2, (vertex_map_table _).1]
  exact ⟨rfl, fun h ↦ (by decide : (0 : Fin 8) ≠ 1) (baseVertex_injective false h)⟩

-- In the other direction, the two lifts of 0 have different images on the dumbbell.
example : projection false (sharedVertex (0, false)) = projection false (sharedVertex (0, true)) ∧
    projection true (sharedVertex (0, false)) ≠ projection true (sharedVertex (0, true)) := by
  simp only [on_vertex, (vertex_map_table _).2, (vertex_map_table _).1]
  exact ⟨trivial, fun h ↦ (by decide : (0 : Fin 8) ≠ 1) (baseVertex_injective true h)⟩

example : ¬ Through (baseVertex true 3) ∧ Through (baseVertex true 2) := by
  constructor
  · exact (through_except_tip _ _).2 rfl
  · by_contra h; exact (by decide : (2 : Fin 8) ≠ 3)
      (baseVertex_injective true ((through_except_tip _ _).1 h))

-- This tests the actual punctured spaces, rather than comparing the degrees of vertices.
example : (∃ f : C(Set.Elem ({baseVertex true 2}ᶜ : Set (Drawing (baseGraph true))), Fin 3),
    Surjective f) ∧ ¬∃ f : C(Set.Elem ({baseVertex false 2}ᶜ : Set (Drawing (baseGraph false))),
    Fin 3), Surjective f := ⟨punctured_dumbbell, punctured_theta _⟩

-- Even the two pendant endpoints have two preimages.
example (d : Bool) : Nat.card ((projection d) ⁻¹' {baseVertex d 3}) = 2 := sheets _ _

-- A supposed common base need not be presented as a graph or equipped with cells.
example (Y : Type*) [TopologicalSpace Y] [PreconnectedSpace Y]
    (p : Drawing (baseGraph false) → Y) (q : Drawing (baseGraph true) → Y) :
    ¬ (IsCoveringMap p ∧ IsCoveringMap q) := connected_base_obstruction p q

end ForkCoverTest
