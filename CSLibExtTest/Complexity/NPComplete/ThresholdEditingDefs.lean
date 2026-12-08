/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThresholdEditingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ThresholdEditing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, bound `0`. -/
private abbrev edge : ThresholdEditingInstance := (2, [(0, 1)], 0)

/-- Two disjoint edges `0 - 1` and `2 - 3`, bound `0`. -/
private abbrev twoK2 : ThresholdEditingInstance := (4, [(0, 1), (2, 3)], 0)

example (i : ThresholdEditingInstance) :
    thresholdEditingDec (bitEncode i) = true ↔ WellFormed i ∧ ThresholdEditingFeasible i := by
  simp [thresholdEditingDec, bitDecode_bitEncode]

/-- Every set of vertices of the edge `0 - 1` is a clique, so zero weights and bound `0` make it
a threshold graph. -/
private theorem edge_threshold (G : SimpleGraph (Fin 2))
    (h : G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩) : ThresholdNumber.IsThresholdGraph G := by
  refine ⟨fun _ => 0, 0, fun S => ⟨fun _ => by simp, fun _ x _ y _ hxy => ?_⟩⟩
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | exact h | exact h.symm

/-- Two disjoint edges `0 - 1` and `2 - 3` (the graph `2K₂`) form no threshold graph: the
cliques `{0, 1}`, `{2, 3}` and the non-cliques `{0, 2}`, `{1, 3}` give contradictory weight
inequalities. -/
private theorem twoK2_not_threshold (H : SimpleGraph (Fin 4))
    (h01 : H.Adj ⟨0, by decide⟩ ⟨1, by decide⟩) (h23 : H.Adj ⟨2, by decide⟩ ⟨3, by decide⟩)
    (n02 : ¬ H.Adj ⟨0, by decide⟩ ⟨2, by decide⟩) (n13 : ¬ H.Adj ⟨1, by decide⟩ ⟨3, by decide⟩) :
    ¬ ThresholdNumber.IsThresholdGraph H := by
  rintro ⟨a, b, h⟩
  have c01 := (h {⟨0, by decide⟩, ⟨1, by decide⟩}).mp (by
    rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => h01)
  have c23 := (h {⟨2, by decide⟩, ⟨3, by decide⟩}).mp (by
    rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => h23)
  have c02 := (h {⟨0, by decide⟩, ⟨2, by decide⟩}).not.mp (by
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]; exact fun hc => n02 (hc (show (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ by decide)))
  have c13 := (h {⟨1, by decide⟩, ⟨3, by decide⟩}).not.mp (by
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]; exact fun hc => n13 (hc (show (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ by decide)))
  rw [Finset.sum_pair (by decide)] at c01 c23 c02 c13
  linarith

/-- The edge is already a threshold graph: no edit is needed. -/
private theorem edge_feasible : ThresholdEditingFeasible edge :=
  ⟨Graph edge, edge_threshold _ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]), by simp⟩

/-- With no edit allowed the graph must already be a threshold graph, and `2K₂` is not. -/
private theorem twoK2_infeasible : ¬ ThresholdEditingFeasible twoK2 := by
  rintro ⟨H, hth, hK⟩
  have hE : symmDiff (Graph twoK2).edgeSet H.edgeSet = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hK)
  have hGH : Graph twoK2 = H := SimpleGraph.edgeSet_injective (symmDiff_eq_bot.mp hE)
  subst hGH
  exact twoK2_not_threshold _ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) hth

/-- The decision problem accepts the encoding of `edge`. -/
example : thresholdEditingDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  simp [thresholdEditingDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `twoK2`. -/
example : WellFormed twoK2 ∧ thresholdEditingDec (bitEncode twoK2) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [thresholdEditingDec, bitDecode_bitEncode, twoK2_infeasible]

/-- Malformed: an edge listed in both orientations, although the edge is a threshold graph. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0) : ThresholdEditingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : thresholdEditingDec [true] = false := by
  have h : bitDecode (α := ThresholdEditingInstance) [true] = none := rfl
  simp [thresholdEditingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThresholdEditing
