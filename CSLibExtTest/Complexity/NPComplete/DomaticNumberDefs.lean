/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DomaticNumberDefs

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : DomaticNumberInstance) :
    domaticNumberDec (bitEncode i) = true ↔ WellFormed i ∧ DomaticNumberFeasible i := by
  simp [domaticNumberDec, bitDecode_bitEncode]

/-- Each endpoint of an edge dominates the edge, so the two singletons are a domatic partition. -/
private theorem edge_feasible :
    DomaticNumberFeasible ((2, [(0, 1)], 2) : DomaticNumberInstance) := by
  refine ⟨2, le_rfl, fun v => v, fun j => ?_⟩
  unfold SimpleGraph.IsDominating
  simp only [Set.mem_ofPred_eq, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert j
  decide

/-- The decision problem accepts the edge with bound `2`. -/
example : domaticNumberDec (bitEncode ((2, [(0, 1)], 2) : DomaticNumberInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : DomaticNumberInstance) := by unfold WellFormed; decide
  simp [domaticNumberDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Without edges a dominating set contains every vertex, so two disjoint ones do not exist. -/
private theorem isolated_infeasible :
    ¬ DomaticNumberFeasible ((2, [], 2) : DomaticNumberInstance) := by
  rintro ⟨k, hk, c, h⟩
  change 2 ≤ k at hk
  obtain ⟨j, hj⟩ : ∃ j : Fin k, c 0 ≠ j := by
    by_cases h0 : (c 0 : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (congrArg Fin.val e)⟩
  rcases h j 0 with h1 | ⟨u, -, hu⟩
  · exact hj h1
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu

/-- The decision problem rejects the well-formed pair of isolated vertices with bound `2`. -/
example : WellFormed ((2, [], 2) : DomaticNumberInstance) ∧
    domaticNumberDec (bitEncode ((2, [], 2) : DomaticNumberInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [domaticNumberDec, bitDecode_bitEncode, isolated_infeasible]

/-- With bound `0` the single class of all vertices is a domatic partition. -/
private theorem bound_zero_feasible : DomaticNumberFeasible ((2, [], 0) : DomaticNumberInstance) :=
  ⟨1, Nat.zero_le _, fun _ => 0, fun _ _ => Or.inl (Subsingleton.elim _ _)⟩

/-- Well-formedness requires a positive bound, so the decision problem rejects bound `0`. -/
example : ¬ WellFormed ((2, [], 0) : DomaticNumberInstance) ∧
    domaticNumberDec (bitEncode ((2, [], 0) : DomaticNumberInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], 0) : DomaticNumberInstance) := by unfold WellFormed; decide
  exact ⟨hw, by simp [domaticNumberDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a bound above the number of vertices, and an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : DomaticNumberInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : DomaticNumberInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : domaticNumberDec [true] = false := by
  have h : bitDecode (α := DomaticNumberInstance) [true] = none := rfl
  simp [domaticNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.DomaticNumber
