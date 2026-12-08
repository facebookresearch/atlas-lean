/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LocatingDominatingSetDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : LocatingDominatingSetInstance) :
    locatingDominatingSetDec (bitEncode i) = true ↔ WellFormed i ∧ LocatingDominatingSetFeasible i := by
  simp [locatingDominatingSetDec, bitDecode_bitEncode]

/-- One vertex with bound `1`. -/
private abbrev one : LocatingDominatingSetInstance := (1, [], 1)

/-- Two isolated vertices with bound `1`. -/
private abbrev two : LocatingDominatingSetInstance := (2, [], 1)

/-- The whole vertex set is locating-dominating: it dominates, and no vertex lies outside it. -/
private theorem univ_locating {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsLocatingDominating G Finset.univ :=
  ⟨fun v => Or.inl (by simp), fun u _ hu => absurd (Finset.mem_univ u) hu⟩

/-- Without edges a dominating set holds every vertex, so two isolated vertices need two. -/
private theorem two_not_feasible : ¬ LocatingDominatingSetFeasible two := by
  rintro ⟨S, hS, hdom, -⟩
  have hmem : ∀ v, v ∈ S := fun v => by
    rcases hdom v with h | ⟨u, -, h⟩
    · exact h
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  change S.card ≤ 1 at hS
  omega

/-- The decision problem accepts one vertex with bound `1`. -/
example : locatingDominatingSetDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Finset.univ, by simp, univ_locating _⟩

/-- It rejects two isolated vertices with bound `1`, a well-formed instance. -/
example : WellFormed two ∧ locatingDominatingSetDec (bitEncode two) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [locatingDominatingSetDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a malformed feasible instance: the graph ignores a loop, so the whole vertex set
still locates and dominates, and only the no-loop requirement rejects it. -/
example : LocatingDominatingSetFeasible ((1, [(0, 0)], 1) : LocatingDominatingSetInstance) ∧
    locatingDominatingSetDec (bitEncode ((1, [(0, 0)], 1) : LocatingDominatingSetInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 1) : LocatingDominatingSetInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨Finset.univ, by simp, univ_locating _⟩, by
    simp [locatingDominatingSetDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge listed twice. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : LocatingDominatingSetInstance) := by
    unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : locatingDominatingSetDec [true] = false := by
  have h : bitDecode (α := LocatingDominatingSetInstance) [true] = none := rfl
  simp [locatingDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet
