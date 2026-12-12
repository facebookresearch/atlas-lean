/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MatchingSwitchDistance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open SimpleGraph SimpleGraph.MatchingSwitch Equiv Finset

private abbrev I := Fin 4
private def hi : I → I := ![1, 2, 3, 3]
private def board (i j : I) : Prop := 0 ≤ j ∧ j ≤ hi i
private instance : DecidableRel board := fun i j => inferInstanceAs (Decidable (0 ≤ j ∧ j ≤ hi i))
private lemma gamma : GammaFree board := gammaFree_intervals (fun _ => 0) hi
  (fun i j => (by decide +kernel : ∀ i j : I, i ≤ j → hi i ≤ hi j) i j)
private def p : State board := ⟨swap 2 3, by decide +kernel⟩
private def q : State board := ⟨(swap (0:I) 1).trans (swap 0 2), by decide +kernel⟩

-- The intervals have three different right endpoints. The computed path uses both
-- ends of the construction and never introduces a forbidden partner.
example : switchWord p.val q.val = [(2, 3), (1, 2), (0, 2)] ∧
    Trace p q [(2, 3), (1, 2), (0, 2)] ∧ (switchGraph board).dist p q = 3 := by
  have h : switchWord p.val q.val = [(2, 3), (1, 2), (0, 2)] := by decide +kernel
  obtain ⟨legal, sz⟩ := switchWord_spec gamma p q; rw [h] at legal sz; exact ⟨h, legal, sz.symm⟩

-- There is no length-four route, but there is a length-five route by backtracking.
example : (¬∃ w : (switchGraph board).Walk p q, w.length = 4) ∧
    ∃ w : (switchGraph board).Walk p q, w.length = 5 := by
  have eq := (switchWord_spec gamma p q).2.trans (gammaFree_distance gamma p q).2
  have sz : (switchWord p.val q.val).length = 3 := by decide +kernel
  have ne : p ≠ q := fun e =>
    (by decide : p.val 0 ≠ q.val 0) (congrArg (fun s : State board => s.val 0) e)
  rw [length_spectrum gamma ne, length_spectrum gamma ne]; exact ⟨by omega, 1, by omega⟩

-- Unlike the interval example, this board forces a detour: a six-cycle on the first
-- three rows has a fourth row as a spare partner. The endpoints agree on that fourth row.
private def detour (i j : I) : Prop := match i.val with
  | 0 => j = 0 ∨ j = 1 ∨ j = 3
  | 1 => j = 1 ∨ j = 2 ∨ j = 3
  | 2 => j = 0 ∨ j = 2 ∨ j = 3
  | _ => j = 0 ∨ j = 3
private instance : DecidableRel detour := fun i j => by unfold detour; split <;> infer_instance
private def x₀ : State detour := ⟨Equiv.refl _, by decide +kernel⟩
private def x₁ : State detour := ⟨(swap 0 3).trans x₀.val, by decide +kernel⟩
private def x₂ : State detour := ⟨(swap 0 1).trans x₁.val, by decide +kernel⟩
private def x₃ : State detour := ⟨(swap 1 2).trans x₂.val, by decide +kernel⟩
private def x₄ : State detour := ⟨(swap 2 3).trans x₃.val, by decide +kernel⟩
private lemma must_disturb {s : State detour} (h : (switchGraph detour).Adj x₀ s) :
    s.val 3 ≠ 3 := by
  obtain ⟨a, b, ne, eq⟩ := h
  have cert : ∀ a b : I, a ≠ b → (∀ i : I, detour i (swap a b i)) → swap a b (3 : I) ≠ 3 := by
    decide +kernel
  have ok (i : I) : detour i (swap a b i) := by simpa [eq, x₀] using s.prop i
  simpa [eq, x₀] using cert a b ne ok

example : deficit x₀ x₄ = 2 ∧ (switchGraph detour).dist x₀ x₄ = 4 := by
  let all : I → I → Prop := fun _ _ => True
  let a : State all := ⟨x₀.val, fun _ => trivial⟩; let b : State all := ⟨x₄.val, fun _ => trivial⟩
  have full : GammaFree all := fun _ _ _ _ _ _ _ _ _ => trivial
  have formula := (switchWord_spec full a b).2.trans (gammaFree_distance full a b).2
  have d : deficit x₀ x₄ = 2 :=
    formula.symm.trans (by decide +kernel : (switchWord x₀.val x₄.val).length = 2)
  refine ⟨d, ?_⟩
  let w : (switchGraph detour).Walk x₀ x₄ :=
    .cons (show (switchGraph detour).Adj x₀ x₁ from ⟨0, 3, by decide, rfl⟩)
    (.cons (show (switchGraph detour).Adj x₁ x₂ from ⟨0, 1, by decide, rfl⟩)
    (.cons (show (switchGraph detour).Adj x₂ x₃ from ⟨1, 2, by decide, rfl⟩)
    (.cons (show (switchGraph detour).Adj x₃ x₄ from ⟨2, 3, by decide, rfl⟩) .nil)))
  have upper : (switchGraph detour).dist x₀ x₄ ≤ 4 := SimpleGraph.dist_le w
  obtain ⟨v, eq⟩ := (show (switchGraph detour).Reachable x₀ x₄ from ⟨w⟩).exists_walk_length_eq_dist
  have no : v.length ≠ deficit x₀ x₄ := by
    intro len; have fixed := fixed_on_geodesic v len (by decide : x₀.val 3 = x₄.val 3)
    have getFirst {u z : State detour} (t : (switchGraph detour).Walk u z) (ne : u ≠ z) :
        ∃ s, (switchGraph detour).Adj u s ∧ s ∈ t.support := by
      cases t with
      | nil => exact (ne rfl).elim
      | cons edge tail => exact ⟨_, edge, List.mem_cons_of_mem _ tail.start_mem_support⟩
    have first := getFirst v (fun eq => (by decide : x₀.val 0 ≠ x₄.val 0)
      (congrArg (fun s : State detour => s.val 0) eq))
    obtain ⟨s, edge, mem⟩ := first; exact must_disturb edge (fixed s mem)
  obtain ⟨k, h⟩ := length_eq_deficit_add_twice v; omega

-- The hexagon has two isolated states, whereas the full three-by-three board has
-- a pair at distance two. Zero rows admit the unique empty word.
example : Nat.card (State (ringBoard 0)) = 2 ∧ switchGraph (ringBoard 0) = ⊥ :=
  ringBoard_obstruction 0
example : switchWord (Equiv.refl (Fin 0)) (Equiv.refl _) = [] := by decide +kernel
