/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Assembly.NodeSafeJunction
import Mathlib.Data.List.Rotate

/-! # Boundary tests for node-safe junctions -/

namespace Cslib.Bioinformatics.Assembly.NodeSafeJunction.Tests

open Omnitig

private abbrev up : Bool × Bool := (false, true)
private abbrev down : Bool × Bool := (true, false)
private abbrev flipGraph (x y : Bool) := x ≠ y
private abbrev fullGraph (_ _ : Bool) := True

private theorem connected (x y : Bool) : Relation.ReflTransGen flipGraph x y := by
  by_cases h : x = y
  · exact h ▸ .refl
  · exact .single h

private theorem noCycleAfterCut : ¬ ∃ c, CycleAt (deleteEdge flipGraph up) false c := by
  rintro ⟨p, hw, hs⟩
  cases p with
  | nil => exact hs.1 rfl
  | cons a p =>
    obtain ⟨i, j⟩ := a
    have hi : i = false := hw.1
    subst i
    cases j with
    | false => exact hw.2.1.1 rfl
    | true => exact hw.2.1.2 rfl

private theorem safeTwoCycle : NodeSafe flipGraph up :=
  (nodeSafe_iff_exists_vertex_without_cycle_after_delete connected
    (by decide : flipGraph false true) (by decide)).mpr
    ⟨false, noCycleAfterCut⟩

private theorem closingOccurrence : Occurs up [down, up] := by
  apply (occurs_iff_mem (G := flipGraph) (e := up) (p := [down, up])
    ⟨by decide, true, rfl, by decide, rfl, by decide, rfl⟩ (by decide)).mpr
  decide

private theorem loopFamily : Reconstruction fullGraph [[(false, false)], [(true, true)]] := by
  constructor
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, false, rfl, trivial, rfl⟩
    · exact ⟨by decide, true, rfl, trivial, rfl⟩
  · intro x
    cases x
    · exact ⟨_, List.mem_cons_self .., by decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide⟩

private theorem unsafeWithLoops : ¬ NodeSafe fullGraph up := by
  intro h
  obtain ⟨p, hp, ho⟩ := h.2.2 _ loopFamily
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact (by decide : ¬ 2 ≤ 1) ho.1

private theorem endsTrue {x : Bool} {p : List (Bool × Bool)} (h : WalkIn fullGraph x p true)
    (hn : p ≠ []) : true ∈ p.map Prod.snd := by
  induction p generalizing x with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => exact List.mem_cons.mpr (Or.inl (h.2.2 : a.2 = true).symm)
    | cons b p => exact List.mem_cons_of_mem _ (ih h.2.2 (by simp))

private theorem uniqueWithLoops (p : List (Bool × Bool)) (h : WalkIn fullGraph false p true)
    (hs : IsPath (incidence Bool) p) : p = [up] := by
  cases p with
  | nil => exact (hs.1 rfl).elim
  | cons a p =>
    obtain ⟨i, j⟩ := a
    obtain rfl : i = false := h.1
    cases p with
    | nil => exact congrArg (fun v => [(false, v)]) (h.2.2 : j = true)
    | cons b p =>
      cases j with
      | false =>
        exact (hs.2.2.2 _ rfl (by simp [incidence, List.dropLast_cons_cons])).elim
      | true =>
        exact ((List.nodup_cons.mp hs.2.2.1).1 (endsTrue h.2.2 (by simp))).elim

-- Uniqueness alone is insufficient, even on a strongly connected two-vertex graph.
private theorem falseConverse :
    (∀ x y, Relation.ReflTransGen fullGraph x y) ∧
    (∀ p, WalkIn fullGraph false p true → IsPath (incidence Bool) p → p = [up]) ∧
    ¬ NodeSafe fullGraph up :=
  ⟨fun _ _ => .single trivial, uniqueWithLoops, unsafeWithLoops⟩

private theorem noEmptyCircle : ¬ IsCircle fullGraph [] := fun h => h.1 rfl

private theorem noVacuousSafety : ¬ NodeSafe (fun x y : Bool => x = false ∧ y = true) up := by
  rintro ⟨_, ⟨R, hR⟩, _⟩
  obtain ⟨p, hp, hx⟩ := hR.2 true
  obtain ⟨c, ⟨hw, hs⟩, _⟩ := exists_cycle_in_support (hR.1 p hp) hx
  cases c with
  | nil => exact hs.1 rfl
  | cons a c => exact Bool.noConfusion (hw.1.symm.trans hw.2.1.1)

private theorem notEverywhereTogether : ¬ ∃ p, p ∈ [[(false, false)], [(true, true)]] ∧
    ∀ x : Bool, x ∈ p.map Prod.fst := by
  rintro ⟨p, hp, hx⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simpa using hx true
  · simpa using hx false

-- A return through 3 need not occupy consecutive positions, even up to rotation.
private abbrev tour : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 1), (1, 3), (3, 0), (0, 4), (4, 5), (5, 0)]

private abbrev triangle : List (Nat × Nat) := [(3, 0), (0, 1), (1, 3)]

private theorem noRotationInTour (k : Nat) : ¬ IsCircularSubwalk (triangle.rotate k) tour := by
  rw [← List.rotate_mod triangle k]
  let r : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩
  intro ⟨n, hn⟩
  let s : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  have mismatch : ∀ (r : Fin 3) (s : Fin 8), ∃ i : Fin 3,
      tour[(s.val + i.val) % 8]? ≠ (triangle.rotate r.val)[i.val]? := by decide
  obtain ⟨i, hi⟩ := mismatch r s
  have hlen : i.val < (triangle.rotate r.val).length := by simp
  have h := hn i.val hlen
  apply hi
  rw [List.getElem?_eq_getElem hlen]
  change tour[(n % 8 + i.val) % 8]? = _
  rw [Nat.mod_add_mod]
  change tour[(n + i.val) % 8]? = some (triangle.rotate (k % 3))[i.val] at h
  exact h

private theorem simpleReturnNotContiguous :
    let G := fun a b => (a, b) ∈ tour
    IsCircle G tour ∧ 3 ∈ tour.map Prod.fst ∧ CycleAt G 3 triangle ∧
      ∀ k, ¬ IsCircularSubwalk (triangle.rotate k) tour := by
  dsimp only
  refine ⟨⟨by decide, 0, ?_⟩, by decide, ⟨?_, by decide, ?_, ?_, ?_⟩, noRotationInTour⟩
  · simp [WalkIn, tour]
  · simp [WalkIn, tour]
  · exact .cons_cons rfl (.cons_cons rfl (.singleton _))
  · decide
  · intro e he
    obtain rfl : e = (3, 0) := by simpa [triangle] using he.symm
    decide

end Cslib.Bioinformatics.Assembly.NodeSafeJunction.Tests
