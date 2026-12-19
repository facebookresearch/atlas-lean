/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ZeroForcingTreePaths
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open SimpleGraph SimpleGraph.ForcingPaths

-- Double star: 2–0–3 and 4–1–5, joined by 0–1. Neither center can finish its
-- path until the other center is black.
private def arc (x y : Fin 6) := (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨
  (x = 1 ∧ (y = 4 ∨ y = 5))
private instance : DecidableRel arc := fun x y => inferInstanceAs
  (Decidable ((x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (x = 1 ∧ (y = 4 ∨ y = 5))))
private abbrev tree := fromRel arc
private instance : DecidableRel tree.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (arc x y ∨ arc y x)))
private def all6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
private lemma isTree : tree.IsTree := isTree_iff_connected_and_card.mpr ⟨by decide +kernel, by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel⟩
private def first : Bool → Fin 6 | false => 2 | true => 4
private def lastV : Bool → Fin 6 | false => 3 | true => 5
private def route : (i : Bool) → tree.Walk (first i) (lastV i)
  | false => .cons (v := 0) (by decide +kernel) (.cons (by decide +kernel) .nil)
  | true => .cons (v := 1) (by decide +kernel) (.cons (by decide +kernel) .nil)
private lemma cover : Cover tree route := by
  constructor
  · intro i; cases i <;> constructor
    all_goals first
      | apply Walk.isChordless_iff_forall_mem_edges.mpr; decide +kernel
      | rw [Walk.isPath_def]; decide +kernel
  · simp only [ExistsUnique]; decide +kernel

-- The first path cannot run to completion before the second begins.
example : (greedy tree (pathMoves tree route [false, true]) {2, 4} 6).1 =
    [(2, 0), (4, 1), (0, 3), (1, 5)] := by decide +kernel
example : Plays tree {2, 4} (greedy tree (pathMoves tree route [false, true]) {2, 4} 6).1
    Finset.univ := by
  have h := (schedule_from_cover tree isTree.isAcyclic route cover [false, true] (by decide)).1
  simpa only [Fintype.card_fin, show Finset.univ.image first = {2, 4} by decide +kernel] using h
example : forcingNumber tree = 2 ∧ pathNumber tree = 2 := by
  have h := within_spec tree all6 (by decide +kernel)
  have le := (h 2).mp (by decide +kernel)
  have gt : ¬forcingNumber tree ≤ 1 := fun b => (by decide +kernel : within tree all6 1 ≠ true)
    ((h 1).mpr b)
  rw [← tree_equality tree isTree]; omega

-- Singleton and empty components, and the sharpness of the forest hypothesis for
-- prescribed starts: in C4 opposite seeds stall, while adjacent seeds win.
example : within (⊥ : SimpleGraph (Fin 3)) [0, 1, 2] 2 = false ∧
    within (⊥ : SimpleGraph (Fin 3)) [0, 1, 2] 3 = true ∧
    within (⊥ : SimpleGraph (Fin 0)) [] 0 = true := by decide +kernel
example : check (cycleGraph 4) [0, 1, 2, 3] {0, 2} = false ∧
    check (cycleGraph 4) [0, 1, 2, 3] {0, 1} = true := by decide +kernel

-- The induced path-cover lower bound can be strict outside forests. K₂,₃ is covered by
-- 2–0–3 and 1–4, whereas its least forcing set has three seeds.
private def part (x y : Fin 5) := x < 2 ∧ 2 ≤ y
private instance : DecidableRel part := fun x y => inferInstanceAs (Decidable (x < 2 ∧ 2 ≤ y))
private abbrev bip := fromRel part
private instance : DecidableRel bip.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (part x y ∨ part y x)))
private def a (i : Fin 2) : Fin 5 := if i = 0 then 2 else 1
private def b (i : Fin 2) : Fin 5 := if i = 0 then 3 else 4
private def two (i : Fin 2) : bip.Walk (a i) (b i) := by
  by_cases h : i = 0
  · simp only [a, b, ite_eq_left h]
    exact .cons (v := 0) (by decide +kernel) (.cons (by decide +kernel) .nil)
  · simp only [a, b, ite_eq_right h]; exact .cons (by decide +kernel) .nil
private lemma two_paths : HasCover bip 2 := by
  refine ⟨a, b, two, ?_, ?_⟩
  · intro i; fin_cases i <;> constructor
    all_goals first
      | apply Walk.isChordless_iff_forall_mem_edges.mpr; decide +kernel
      | rw [Walk.isPath_def]; decide +kernel
  · simp only [ExistsUnique]; decide +kernel
example : pathNumber bip < forcingNumber bip := by
  have small := (pathNumber_le_iff bip 2).mpr ⟨2, le_rfl, two_paths⟩
  have no : ¬forcingNumber bip ≤ 2 := fun h =>
    (by decide +kernel : within bip (List.finRange 5) 2 ≠ true)
      ((within_spec bip (List.finRange 5) (by decide +kernel) 2).mpr h)
  omega
example : within bip (List.finRange 5) 3 = true := by decide +kernel
example : replay tree {2, 4} [(2, 0), (0, 3)] = none ∧
    replay tree {2, 4} [(2, 0), (4, 1), (0, 3), (1, 5)] = some Finset.univ := by decide +kernel
