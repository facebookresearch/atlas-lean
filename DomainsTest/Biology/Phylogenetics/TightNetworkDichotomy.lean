/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TightNetworkDichotomy
import Mathlib.Tactic.FinCases

/-! Boundary cases for the planted root, label bounds, and the direction of leaf restriction. -/

@[expose] public section

namespace PhylogeneticNetwork

private theorem acyclic_of_increasing {v : ℕ} (E : Finset (Fin v × Fin v))
    (hlt : ∀ a b, (a, b) ∈ E → a < b) : (Digraph.mk (fun a b => (a, b) ∈ E)).IsAcyclic := by
  have pos {a b : Fin v} (h : Relation.TransGen (fun i j => (i, j) ∈ E) a b) : a < b := by
    induction h with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact ih.trans (hlt _ _ h)
  exact fun a h => (lt_irrefl a) (pos h)

private def singleLeaf : Presentation (Finset.range 1) 2 where
  root := 0
  edges := {(0, 1)}
  label := fun _ => 1
  injective_label := by
    intro a b _
    apply Subtype.ext
    have ha := Finset.mem_range.mp a.2
    have hb := Finset.mem_range.mp b.2
    omega
  acyclic := acyclic_of_increasing _ (by decide)
  reachable := by
    intro a
    fin_cases a
    · exact .refl
    · exact .single (by decide)
  degrees := by decide
  leaves := by
    intro a
    change (∃ _ : ↥(Finset.range 1), (1 : Fin 2) = a) ↔ _
    fin_cases a <;> decide

private def cherry : Presentation (Finset.range 2) 4 where
  root := 0
  edges := {(0, 1), (1, 2), (1, 3)}
  label := fun i => if i.val = 0 then 2 else 3
  injective_label := by decide
  acyclic := acyclic_of_increasing _ (by decide)
  reachable := by
    intro a
    fin_cases a
    · exact .refl
    · exact .single (by decide)
    · exact Relation.ReflTransGen.tail (b := (1 : Fin 4)) (.single (by decide)) (by decide)
    · exact Relation.ReflTransGen.tail (b := (1 : Fin 4)) (.single (by decide)) (by decide)
  degrees := by decide
  leaves := by
    intro a
    change (∃ i : ↥(Finset.range 2), (if i.val = 0 then 2 else 3 : Fin 4) = a) ↔ _
    fin_cases a <;> decide

private def tipNetwork : Network := ⟨_, _, Quot.mk _ singleLeaf⟩
private def cherryNetwork : Network := ⟨_, _, Quot.mk _ cherry⟩

-- Allowed labels need only be a subset: the one-leaf tree belongs to the sample for n = 2.
example : tipNetwork ∈ sample Set.univ 2 := ⟨Set.mem_univ _, Finset.range_mono (by decide)⟩

example : tipNetwork ∉ sample Set.univ 0 := by
  rintro ⟨_, hh⟩
  exact (by decide : ¬ (0 ∈ Finset.range 0)) (hh (by decide : 0 ∈ Finset.range 1))

-- Restriction is downward in the leaf set, not cherry attachment.
example : ¬ IsLeafRestriction cherryNetwork tipNetwork := by
  rintro ⟨hh, _⟩
  exact (by decide : ¬ (1 ∈ Finset.range 1)) (hh (by decide : 1 ∈ Finset.range 2))

-- Keeping the first taxon of the cherry prunes the other pendant edge, then suppresses vertex 1.
example : IsLeafRestriction tipNetwork cherryNetwork := by
  let hs : Finset.range 1 ⊆ Finset.range 2 := Finset.range_mono (by decide)
  let E (a b : Fin 4) := (a, b) ∈ cherry.edges
  let P (a b : Fin 4) := E a b ∧ ∃ i : ↥(Finset.range 1),
    Relation.ReflTransGen E b (cherry.label ⟨i.val, hs i.2⟩)
  let path (a b : Fin 4) := (a, b) ∈ ({(0, 1), (1, 2)} : Finset _)
  let B (a b : Fin 4) := (a, b) = (0, 2)
  let i₀ : ↥(Finset.range 1) := ⟨0, by decide⟩
  have hlabel (i : ↥(Finset.range 1)) : cherry.label ⟨i.val, hs i.2⟩ = 2 := by
    have h : i.val = 0 := by have := Finset.mem_range.mp i.2; omega
    simp [cherry, h]
  have hP : P = path := by
    funext a b
    apply propext
    constructor
    · rintro ⟨he, i, hi⟩
      rw [hlabel i] at hi
      have hbad : b ≠ 3 := by
        rintro rfl
        rcases hi.cases_head with heq | ⟨c, hc, _⟩
        · exact (by decide : (3 : Fin 4) ≠ 2) heq
        · exact (by decide : ∀ c, ¬ E 3 c) c hc
      exact (by decide : ∀ a b, E a b → b ≠ 3 → path a b) a b he hbad
    · intro hab
      refine ⟨(by decide : ∀ a b, path a b → E a b) a b hab, i₀, ?_⟩
      rw [hlabel i₀]
      rcases (by decide : ∀ a b, path a b → b = 1 ∨ b = 2) a b hab with rfl | rfl
      · exact .single (by decide)
      · exact .refl
  let e : Fin 2 ↪ Fin 4 := ⟨fun i => if i = 0 then 0 else 2, by decide⟩
  refine ⟨hs, singleLeaf, cherry, rfl, rfl, B, e, ?_, rfl, ?_, ?_⟩
  · change Relation.ReflTransGen Suppresses P B
    rw [hP]
    apply Relation.ReflTransGen.single
    refine ⟨0, 1, 2, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · intro i
    exact (hlabel i).symm
  · change ∀ a b : Fin 4, B a b ↔ ∃ u w : Fin 2, (u, w) ∈ singleLeaf.edges ∧ e u = a ∧ e w = b
    decide

-- Suppressing the middle of a directed triangle coalesces the two copies of its shortcut.
example : Suppresses (fun a b : Fin 3 => (a, b) ∈ ({(0, 1), (1, 2), (0, 2)} : Finset _))
    (fun a b => (a, b) = (0, 2)) := by
  refine ⟨0, 1, 2, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- A self-loop on the only vertex does not admit any suppression, even back to itself.
example (B : Unit → Unit → Prop) : ¬ Suppresses (fun _ _ => True) B := by
  rintro ⟨u, x, _, hxu, _⟩
  exact hxu (Subsingleton.elim x u)

-- Restricting and relabeling cannot increase the number of vertices. The two-vertex bound gives
-- a nonempty class satisfying all three closure conditions.
example : IsRestrictionClosed {N : Network | N.vertices ≤ 2} := by
  refine ⟨⟨?_, ⟨fun _ => 2, fun _ hp => hp⟩⟩, ?_⟩
  · rintro N hN M ⟨_, _, _, _, e, _⟩
    have h : M.vertices = N.vertices := by simpa using Fintype.card_congr e
    exact h.le.trans hN
  · rintro N hN M ⟨_, _, _, _, _, _, e, _⟩
    have h : M.vertices ≤ N.vertices := by
      simpa using Fintype.card_le_of_injective e e.injective
    exact h.trans hN

example : tipNetwork ∈ {N : Network | N.vertices ≤ 2} := by decide

-- A class of zero size has zero relative proportion, even as its own ambient class.
example (n : ℕ) : proportion ∅ ∅ n = 0 := by simp [proportion]

end PhylogeneticNetwork
