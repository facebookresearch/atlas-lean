/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalDominatingSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2` with the bound `K`. -/
private abbrev path (K : ℕ) : TotalDominatingSetInstance := (3, [(0, 1), (1, 2)], K)

private theorem path_adj (K : ℕ) (u v : Fin 3) : (Graph (path K)).Adj u v ↔ u ≠ v ∧
    (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
  SimpleGraph.fromRel_adj _ _ _

/-- `{0, 1}` totally dominates the path: `1` is a neighbour of `0` and `2`, and `0` of `1`. -/
private theorem path_feasible : TotalDominatingSetFeasible (path 2) := by
  refine ⟨{0, 1}, by decide, fun v => ?_⟩
  fin_cases v
  · exact ⟨1, by simp, (path_adj 2 1 0).2 (by decide)⟩
  · exact ⟨0, by simp, (path_adj 2 0 1).2 (by decide)⟩
  · exact ⟨1, by simp, (path_adj 2 1 2).2 (by decide)⟩

/-- A total dominating set has at least two vertices: the neighbour `u` it gives `0` needs a
neighbour of its own in the set, which is not `u`. -/
private theorem two_le_card {i : TotalDominatingSetInstance} (h : 0 < i.1) {S : Finset (Fin i.1)}
    (hS : ∀ v, ∃ u ∈ S, (Graph i).Adj u v) : 2 ≤ S.card := by
  obtain ⟨u, hu, -⟩ := hS ⟨0, h⟩
  obtain ⟨w, hw, hwu⟩ := hS u
  have : ({w, u} : Finset (Fin i.1)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rwa [Finset.card_pair hwu.ne] at this

/-- One vertex is not a total dominating set. -/
private theorem path_not_feasible : ¬ TotalDominatingSetFeasible (path 1) := by
  rintro ⟨S, hS, h⟩
  have := two_le_card (by decide) h
  change S.card ≤ 1 at hS
  omega

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TotalDominatingSetInstance) :
    totalDominatingSetDec (bitEncode i) = true ↔ WellFormed i ∧ TotalDominatingSetFeasible i := by
  simp [totalDominatingSetDec, bitDecode_bitEncode]

/-- The path is accepted with the bound `2`. -/
example : totalDominatingSetDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed; decide
  simp [totalDominatingSetDec, bitDecode_bitEncode, hw, path_feasible]

/-- Unlike a dominating set, a total dominating set must dominate its own vertices: `{1}`
dominates the path but is not total, and with the bound `1` the path is a well-formed
no-instance. -/
example : ¬ (∃ u ∈ ({1} : Finset (Fin 3)), (Graph (path 1)).Adj u 1) ∧
    totalDominatingSetDec (bitEncode (path 1)) = false := by
  refine ⟨fun ⟨u, hu, h⟩ => ?_, by simp [totalDominatingSetDec, bitDecode_bitEncode,
    path_not_feasible]⟩
  rw [Finset.mem_singleton] at hu
  subst hu
  exact h.ne rfl

/-- An isolated vertex has no neighbour, so no set totally dominates it. -/
example : ¬ TotalDominatingSetFeasible ((1, [], 1) : TotalDominatingSetInstance) := by
  rintro ⟨S, -, h⟩
  obtain ⟨u, -, hu⟩ := h 0
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : TotalDominatingSetInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : totalDominatingSetDec [true] = false := by
  have h : bitDecode (α := TotalDominatingSetInstance) [true] = none := rfl
  simp [totalDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
