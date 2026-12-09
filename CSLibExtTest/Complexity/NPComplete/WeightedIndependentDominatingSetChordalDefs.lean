/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedIndependentDominatingSetChordalDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedIndependentDominatingSetChordal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge with weights `1` and `5`, bound `1`. -/
private abbrev edge : WeightedIndependentDominatingSetChordalInstance := (2, [(0, 1)], [1, 5], 1)

/-- One vertex of weight `2`, bound `1`. -/
private abbrev heavy : WeightedIndependentDominatingSetChordalInstance := (1, [], [2], 1)

example (i : WeightedIndependentDominatingSetChordalInstance) :
    weightedIndependentDominatingSetChordalDec (bitEncode i) = true ↔
      WellFormed i ∧ WeightedIndependentDominatingSetChordalFeasible i := by
  simp [weightedIndependentDominatingSetChordalDec, bitDecode_bitEncode]

/-- A graph on at most three vertices has no induced cycle of length `4` or more. -/
private theorem no_long_cycle {n : ℕ} (hn : n ≤ 3) (G : SimpleGraph (Fin n)) (k : ℕ) (hk : 4 ≤ k) :
    ¬ (SimpleGraph.cycleGraph k).IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The light end `{0}` is independent and dominates the edge, with weight `1`. -/
private theorem edge_feasible : WeightedIndependentDominatingSetChordalFeasible edge := by
  refine ⟨{⟨0, by decide⟩}, ⟨by simp [SimpleGraph.IsIndepSet], fun v => ?_⟩, by simp⟩
  fin_cases v
  · exact Or.inl (by simp)
  · exact Or.inr ⟨⟨0, by decide⟩, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

/-- The heavy end alone also dominates, but its weight `5` exceeds the bound. -/
example : ∑ v ∈ ({⟨1, by decide⟩} : Finset (Fin 2)), edge.2.2.1.getD v 0 = 5 := rfl

/-- An isolated vertex must be in every dominating set: weight `2` exceeds `1`. -/
private theorem heavy_infeasible : ¬ WeightedIndependentDominatingSetChordalFeasible heavy := by
  rintro ⟨D, ⟨-, hdom⟩, hw⟩
  have h0 : (⟨0, by decide⟩ : Fin 1) ∈ D := by
    rcases hdom ⟨0, by decide⟩ with h | ⟨u, -, hu⟩
    · exact h
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  have : D = {⟨0, by decide⟩} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨h0, fun x _ => Subsingleton.elim _ _⟩
  subst this
  exact absurd hw (by decide)

/-- The decision problem accepts the encoding of `edge`. -/
example : weightedIndependentDominatingSetChordalDec (bitEncode edge) = true := by
  have hw : WellFormed edge := ⟨by decide, by decide, no_long_cycle (by decide) _⟩
  simp [weightedIndependentDominatingSetChordalDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `heavy`. -/
example : WellFormed heavy ∧
    weightedIndependentDominatingSetChordalDec (bitEncode heavy) = false := by
  refine ⟨⟨by decide, by decide, no_long_cycle (by decide) _⟩, ?_⟩
  simp [weightedIndependentDominatingSetChordalDec, bitDecode_bitEncode, heavy_infeasible]

/-- Malformed: one weight too few, although the instance is feasible. -/
example : ¬ WellFormed ((2, [(0, 1)], [1], 1) : WeightedIndependentDominatingSetChordalInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- Malformed: an edge listed in both orientations. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], [1, 1], 1) :
    WeightedIndependentDominatingSetChordalInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedIndependentDominatingSetChordalDec [true] = false := by
  have h : bitDecode (α := WeightedIndependentDominatingSetChordalInstance) [true] = none := rfl
  simp [weightedIndependentDominatingSetChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedIndependentDominatingSetChordal
