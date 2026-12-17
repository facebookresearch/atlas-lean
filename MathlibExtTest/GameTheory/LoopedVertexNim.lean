/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LoopedVertexNim
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-! # Looped Vertex Nim on paths -/

open Finset SimpleGraph MathlibExt.GameTheory.LoopedVertexNim

private def weights (v : Fin 4) : ℕ := if v = 2 then 5 else 1
private def units := (univ : Finset (Fin 4)).filter (fun v => weights v = 1)

-- The heavy vertex 2 separates the unit pair 0--1 from the single unit vertex 3.
private theorem side {a b : Fin 4} (h : Linked (pathGraph 4) units a b) : a.val < 2 ↔ b.val < 2 := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    exact ih.trans ((by decide : ∀ x ∈ units, ∀ y ∈ units, (pathGraph 4).Adj x y →
      (x.val < 2 ↔ y.val < 2)) _ step.1 _ step.2.1 step.2.2)

private theorem pair_component : unitComponent (pathGraph 4) univ weights 0 = {0, 1} := by
  classical
  ext x
  change x ∈ units.filter (Linked (pathGraph 4) units 0) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨_, p⟩
    exact (by decide : ∀ v : Fin 4, v.val < 2 → v ∈ ({0, 1} : Finset _)) x ((side p).mp (by decide))
  · simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
    · exact ⟨by decide, .refl⟩
    · exact ⟨by decide, .single ⟨by decide, by decide, by decide⟩⟩

private theorem isolated_component : unitComponent (pathGraph 4) univ weights 3 = {3} := by
  classical
  ext x
  change x ∈ units.filter (Linked (pathGraph 4) units 3) ↔ _
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hx, p⟩
    exact (by decide : ∀ v ∈ units, ¬ v.val < 2 → v = 3) x hx (fun h =>
      (by decide : ¬ (3 : Fin 4).val < 2) ((side p).mpr h))
  · rintro rfl; exact ⟨by decide, .refl⟩

-- These are opposite outcomes on the very same board and weights, not the parity of the
-- global unit count. The heavy starting vertex wins as well.
example : Wins (pathGraph 4) univ weights 0 ∧ ¬ Wins (pathGraph 4) univ weights 3 ∧
    Wins (pathGraph 4) univ weights 2 := by
  have hc := connected_pathGraph.mpr (by decide : 4 ≠ 0)
  have hp : ∀ v, 0 < weights v := by decide
  rw [outcome _ hc _ hp 0, outcome _ hc _ hp 3, outcome _ hc _ hp 2]
  simp [weights, pair_component, isolated_component]

-- Draining the internal unit 1 creates the new edge 0--2, while the drained label has
-- no edges. With all heaps equal to one this graph change does not alter the parity count.
example : ¬ (pathGraph 4).Adj 0 2 ∧ (shortcut (pathGraph 4) 1).Adj 0 2 ∧
    ¬ (shortcut (pathGraph 4) 1).Adj 1 2 ∧ ¬ Wins (pathGraph 4) univ (fun _ => 1) 1 := by
  refine ⟨by decide, ?_, fun h => h.1 rfl, ?_⟩
  · exact ⟨by decide, by decide, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · rw [outcome _ (connected_pathGraph.mpr (by decide)) _ (by simp)]
    simp [Nat.odd_iff]

-- On heaps (2,1) draining the heavy heap gives the other player the last move. Reducing
-- it to one and using its self loop instead leaves a losing all-unit two-vertex path.
example :
    let w : Fin 2 → ℕ := fun v => if v = 0 then 2 else 1
    Wins (pathGraph 2) univ w 0 ∧ ¬ Wins (pathGraph 2) univ (Function.update w 0 1) 0 ∧
    Wins (shortcut (pathGraph 2) 0) (univ.erase 0) (Function.update w 0 0) 1 := by
  dsimp only
  refine ⟨wins_of_heavy _ _ _ (mem_univ _) (by decide), ?_, ?_⟩
  · rw [outcome _ (connected_pathGraph.mpr (by decide)) _ (by decide)]
    simp only [ite_eq_left (by decide : ∀ x : Fin 2,
      Function.update (fun v => if v = 0 then 2 else 1) 0 1 x = 1), Fintype.card_fin, Nat.odd_iff]
    decide
  · rw [Wins.eq_def]
    exact ⟨by decide, Or.inr ⟨by decide, Or.inl (by decide)⟩⟩

-- An odd all-unit path is winning from every initial token, including both endpoints.
example (k : ℕ) (u : Fin (2 * k + 1)) : Wins (pathGraph (2 * k + 1)) univ (fun _ => 1) u := by
  rw [outcome _ (connected_pathGraph.mpr (by omega)) _ (by simp)]
  simp
