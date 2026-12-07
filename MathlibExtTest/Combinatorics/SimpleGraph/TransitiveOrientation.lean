/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TransitiveOrientation

namespace SimpleGraph

private def edgeDirection (x y : Fin 3) : Prop := x = 0 ∧ y = 1

private instance : DecidableRel edgeDirection := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def oneEdge : SimpleGraph (Fin 3) := fromRel edgeDirection

private instance : DecidableRel oneEdge.Adj := inferInstanceAs (DecidableRel (fromRel _).Adj)

private def nonedgeDirection (x y : Fin 3) : Prop := y = 2 ∧ x ≠ 2

private instance : DecidableRel nonedgeDirection :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem edgeOrientation : oneEdge.IsTransitiveOrientation edgeDirection := by
  have htrans : ∀ x y z, edgeDirection x y → edgeDirection y z → edgeDirection x z := by decide
  exact (isTransitiveOrientation_iff oneEdge edgeDirection).2 ⟨by decide, fun {_ _ _} => htrans _ _ _⟩

private theorem nonedgeOrientation : oneEdgeᶜ.IsTransitiveOrientation nonedgeDirection := by
  have htrans : ∀ x y z, nonedgeDirection x y → nonedgeDirection y z → nonedgeDirection x z := by
    decide
  exact (isTransitiveOrientation_iff oneEdgeᶜ nonedgeDirection).2
    ⟨by decide, fun {_ _ _} => htrans _ _ _⟩

-- On this graph both orientations have arcs, and their common stabilizer is trivial.
private theorem fixesBoth_iff_eq_one (σ : oneEdge ≃g oneEdge) :
    ((∀ x y, edgeDirection (σ x) (σ y) ↔ edgeDirection x y) ∧
      (∀ x y, nonedgeDirection (σ x) (σ y) ↔ nonedgeDirection x y)) ↔ σ = 1 := by
  constructor
  · rintro ⟨hG, hGc⟩
    exact σ.eq_one_of_preserves_transitive_orientations edgeOrientation nonedgeOrientation hG hGc
  · rintro rfl
    exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

private def swapEnds : oneEdge ≃g oneEdge where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := (by decide : ∀ x y,
    oneEdge.Adj (Equiv.swap 0 1 x) (Equiv.swap 0 1 y) ↔ oneEdge.Adj x y) _ _

-- This automorphism fixes the complement orientation and reverses the graph's sole directed edge.
private theorem swap_preserves_only_nonedge_direction :
    swapEnds ≠ 1 ∧
      (∀ x y, nonedgeDirection (swapEnds x) (swapEnds y) ↔ nonedgeDirection x y) ∧
      ¬ (∀ x y, edgeDirection (swapEnds x) (swapEnds y) ↔ edgeDirection x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun σ : oneEdge ≃g oneEdge => σ 0) h
    exact (by decide : swapEnds 0 ≠ (1 : oneEdge ≃g oneEdge) 0) h0
  · decide
  · decide

-- A relation with a loop cannot be a transitive orientation even on a one-vertex graph.
private theorem loop_is_not_an_orientation :
    ¬ (⊥ : SimpleGraph Unit).IsTransitiveOrientation (fun _ _ => True) := by
  intro h
  exact ((isTransitiveOrientation_iff _ _).1 h).1 () () |>.2 (Or.inl trivial)

end SimpleGraph
