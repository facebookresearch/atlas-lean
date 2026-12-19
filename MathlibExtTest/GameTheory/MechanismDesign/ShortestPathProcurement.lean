/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ShortestPathProcurement
import Mathlib.Tactic

/-! # Two route choices, an unreplaceable edge, and repeated backup costs

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.2, p. 285. The finite reports, opposing tie choices, absence test and twelve-edge payment calculation below are examples proved here. -/

open MathlibExt.GameTheory.PathProcurement Finset SimpleGraph Function

-- The two edges of the selected path each cost one; the direct competing route costs four.
-- Raising the first report to three ties the two routes, and raising it to four loses.
private def family : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
private def bids : Fin 3 → ℝ := ![1, 1, 4]

private lemma noFirst : family.filter (fun A => (0 : Fin 3) ∉ A) = {{2}} := by decide
private lemma useFirst {A : Finset (Fin 3)} (hA : A ∈ family) (ha : 0 ∈ A) : A = {0, 1} := by
  rcases (show A = {0, 1} ∨ A = {2} by simpa [family] using hA) with h | rfl
  · exact h
  · norm_num at ha

private lemma deleted : replacement family bids 0 = some 4 := by
  classical
  unfold replacement; simp [noFirst, bids]

private lemma required : IsLeast {r : ℝ | ∃ A ∈ family, (0 : Fin 3) ∈ A ∧
    r = ∑ a ∈ A.erase 0, bids a} 1 := by
  refine ⟨⟨{0, 1}, by decide, by decide, by norm_num [bids]⟩, ?_⟩
  rintro _ ⟨A, ha, h, rfl⟩; rw [useFirst ha h]; norm_num [bids]

example : transfer family bids {0, 1} 0 = some 3 ∧ transfer family bids {0, 1} 2 = some 0 ∧
    (∃ U W, Cheapest family (update bids 0 3) U ∧ 0 ∉ U ∧
      Cheapest family (update bids 0 3) W ∧ 0 ∈ W) ∧
    ∀ U, Cheapest family (update bids 0 4) U → 0 ∉ U := by
  have h := cutoff family bids 0 deleted required
  norm_num only [show (4 : ℝ) - 1 = 3 by norm_num] at h
  refine ⟨?_, ?_, h.2, fun U hu => (h.1 4 U hu).2.1 (by norm_num)⟩
  · rw [transfer, ite_eq_left (by decide), deleted, Option.map_some]; norm_num [bids]
  · norm_num [transfer]

-- The owner's true cost stays one after the losing report. Its truthful utility is two,
-- not the payment three; the alternative path eliminates that utility.
example : let W : Finset (Fin 3) := {0, 1}; let U : Finset (Fin 3) := {2}
    Cheapest family bids W ∧ Cheapest family (update bids 0 4) U ∧
    transfer family bids W 0 = some 3 ∧ transfer family (update bids 0 4) U 0 = some 0 ∧
    (4 : ℝ) - (∑ a ∈ W, bids a) = 2 ∧ (4 : ℝ) - (∑ a ∈ U, bids a) = 0 := by
  intro W U; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Cheapest, family, W, bids]
  · norm_num [Cheapest, family, U, bids]
  · rw [transfer, ite_eq_left (by decide +revert), deleted, Option.map_some]; norm_num [W, bids]
  · simp [U, transfer]
  · norm_num [W, bids]
  · norm_num [U, bids]

-- With eleven chain edges plus the shortcut, truth costs eleven and the backup costs 22.
-- Payments total 132, twelve times the selected cost and six times the one backup cost.
example : let G := pathGraph 12; let s := Fin.last 11; let t : Fin 12 := 0
    let e := s(s, t); let H := G ⊔ edge s t; let S := G.edgeFinset
    let c := fun a => if a = e then (22 : ℝ) else 1
    H.edgeSet.ncard = 12 ∧ (∑ a ∈ S, c a) = 11 ∧
      (∑ a ∈ S, (transfer (routes H s t) c S a).getD 0) = 132 := by
  have h := linear_overpayment 9 22 (by norm_num)
  intro G s t e H S c
  have len : (∑ a ∈ S, c a) = 11 := by convert h.2.2.1 using 1; norm_num
  refine ⟨h.1, len, ?_⟩
  calc _ = (∑ a ∈ S, c a) * (22 - (∑ a ∈ S, c a) + 1) := h.2.2.2.2.2.1
       _ = 132 := by rw [len]; norm_num

-- In the connected two-vertex graph, deleting its only link disconnects the terminals.
-- No finite critical payment exists; it is not a zero payment to a losing bidder.
example (c : Sym2 Bool → ℝ) : replacement (routes (⊤ : SimpleGraph Bool) false true) c
    s(false, true) = none := by
  have eq : (⊤ : SimpleGraph Bool).deleteEdges {s(false, true)} = ⊥ := by
    ext a b; cases a <;> cases b <;> decide
  have h := (replacement_distance (⊤ : SimpleGraph Bool) false true s(false, true) c).2.1
  cases hx : replacement (routes (⊤ : SimpleGraph Bool) false true) c s(false, true) with
  | none => rfl
  | some d => have no := h.mp ⟨d, hx⟩; rw [eq, reachable_bot] at no; contradiction

-- A single route consisting of edge `0`: the procured indispensable edge has no finite transfer
-- (`none`), while the unused edge `1` receives `some 0`.
private def single : Finset (Finset (Fin 2)) := {{0}}

example (c : Fin 2 → ℝ) : Cheapest single c {0} ∧ transfer single c {0} 0 = none ∧
    transfer single c {0} 1 = some 0 := by
  have h := (indispensable single (by decide) c 0 (by decide)).1
  refine ⟨⟨by decide, fun B hB => ?_⟩, ?_, ?_⟩
  · rw [show B = {0} by simpa [single] using hB]
  · simp [transfer, h]
  · simp [transfer]
