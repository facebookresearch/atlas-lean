/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TwoEndedTemplate

/-!
# Tests for the digraph of a bipartite template

The two-color and three-color crowns have different tiles but the same number of ends.
A length-two arc tests independent changes of coordinates at consecutive boundaries.
-/

namespace MathlibExtTest.GraphTheory.TwoEndedTemplate

open MathlibExt.Combinatorics.DigraphTemplate
open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

private abbrev C (q : ℕ) := layerDigraph (fun a b : Fin q ↦ a ≠ b)

-- With two colors the tile is a union of bicliques, not one complete bipartite graph.
example : (∀ u u' v v' : Fin 2 × Fin 2, (C 2).Adj (0, u) (1, v) → (C 2).Adj (0, u') (1, v) →
    (C 2).Adj (0, u) (1, v') → (C 2).Adj (0, u') (1, v')) ∧ ¬ (C 2).Adj (0, 0, 0) (1, 1, 0) := by
  exact ⟨((crown_layer_properties 2 le_rfl).2.2.2 0).2.2.mpr rfl, fun h ↦ h.2 rfl⟩

-- Each layer of the six-cycle template has nine vertices, but the infinite graph has two ends.
example : {v : ℤ × Fin 3 × Fin 3 | v.1 = -7}.ncard = 9 ∧
    (SimpleGraph.fromRel (C 3).Adj).end.ncard = 2 := by
  obtain ⟨_, ends, _, layers⟩ := crown_layer_properties 3 (by decide)
  exact ⟨(layers (-7)).2.1, ends⟩

-- A pointwise match cannot use just one global permutation of the left colors:
-- the first arc has a constant left color and the second one does not.
example : ∃ σ : Equiv.Perm (ℤ × Fin 3 × Fin 3), IsAutomorphism (C 3) σ ∧
    σ (0, 0, 1) = (7, 1, 2) ∧ σ (1, 0, 1) = (8, 0, 2) ∧ σ (2, 0, 1) = (9, 0, 2) := by
  let x : ℕ → ℤ × Fin 3 × Fin 3 := fun i ↦ (i, 0, 1)
  let y : ℕ → ℤ × Fin 3 × Fin 3 := fun i ↦ (7 + i, if i = 0 then 1 else 0, 2)
  have hx : IsSArc (C 3) 2 x := by
    refine ⟨fun i _ ↦ ⟨by simp [x], (by decide : (0 : Fin 3) ≠ 1)⟩, ?_⟩
    intro i _ eq; have := congrArg Prod.fst eq; dsimp [x] at this; omega
  have hy : IsSArc (C 3) 2 y := by
    refine ⟨fun i _ ↦ ⟨by dsimp [y]; omega, ?_⟩, ?_⟩
    · change (if i = 0 then (1 : Fin 3) else 0) ≠ 2; split <;> decide
    · intro i _ eq; have := congrArg Prod.fst eq; dsimp [y] at this; omega
  obtain ⟨σ, aut, act⟩ := (crown_layer_properties 3 (by decide)).2.2.1 2 x y hx hy
  exact ⟨σ, aut, act 0 (by decide), act 1 (by decide), act 2 le_rfl⟩

-- Changing the integer level map cannot repair the missing fourth arc. The same four vertices
-- still lie in two consecutive levels, even when the level of the first pair is not fixed.
example (h : ℤ × Fin 3 × Fin 3 → ℤ) (step : ∀ u v, (C 3).Adj u v → h v = h u + 1) :
    ∃ z, h (0, 0, 0) = z ∧ h (0, 1, 0) = z ∧ h (1, 0, 2) = z + 1 ∧ h (1, 0, 1) = z + 1 ∧
      (C 3).Adj (0, 0, 0) (1, 0, 2) ∧ (C 3).Adj (0, 1, 0) (1, 0, 2) ∧
      (C 3).Adj (0, 0, 0) (1, 0, 1) ∧ ¬ (C 3).Adj (0, 1, 0) (1, 0, 1) := by
  obtain ⟨c, eq⟩ := level_maps_translate (C 3) (crown_layer_properties 3 (by decide)).1
    Prod.fst h (fun _ _ arc ↦ arc.1) step
  refine ⟨c, by simpa using eq (0, 0, 0), by simpa using eq (0, 1, 0),
    by simpa [add_comm] using eq (1, 0, 2), by simpa [add_comm] using eq (1, 0, 1),
    ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, fun arc ↦ arc.2 rfl⟩

-- Finite levels alone do not ensure arcs exist: the single-color crown has none.
example (u v : ℤ × Fin 1 × Fin 1) : ¬ (C 1).Adj u v := fun h ↦ h.2 (Subsingleton.elim _ _)

-- The asymmetric P₄ template has no isolated vertices. Its center edge cannot be
-- sent to a leaf edge by a part-preserving automorphism, but its lift still has two ends.
private abbrev corner : Fin 2 → Fin 2 → Prop := fun a b ↦ a = 0 ∨ b = 0

example : (SimpleGraph.fromRel (layerDigraph corner).Adj).Connected ∧
    (SimpleGraph.fromRel (layerDigraph corner).Adj).end.ncard = 2 ∧
    ¬ (∀ a b c d, corner a b → corner c d → ∃ (p q : Equiv.Perm (Fin 2)),
       (∀ x y, corner (p x) (q y) ↔ corner x y) ∧ p a = c ∧ q b = d) := by
  obtain ⟨hc, he⟩ := layerDigraph_connected_two_ends corner
    (fun a ↦ ⟨0, Or.inr rfl⟩) (fun b ↦ ⟨0, Or.inl rfl⟩)
  refine ⟨hc, he, ?_⟩
  intro h
  obtain ⟨p, q, compat, p0, q0⟩ := h 0 0 1 0 (Or.inl rfl) (Or.inr rfl)
  have p1 : p 0 ≠ 0 := by simp [p0]
  have q1 : q 1 ≠ 0 := by rw [← q0]; exact q.injective.ne (by decide)
  exact ((compat 0 1).mpr (Or.inl rfl)).elim p1 q1

end MathlibExtTest.GraphTheory.TwoEndedTemplate
