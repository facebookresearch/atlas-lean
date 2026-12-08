/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BranchwidthDefs

namespace MetaMathlibExt.Complexity.NPComplete.Branchwidth

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BranchwidthInstance) :
    branchwidthDec (bitEncode i) = true ↔ WellFormed i ∧ BranchwidthFeasible i := by
  simp [branchwidthDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`, edges listed as `0 - 1`, `1 - 2`, `0 - 2`; bound `K`. -/
private abbrev triangle (K : ℕ) : BranchwidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle has branchwidth `2`, so bound `1` fails. Take the leaf `x` of `T` holding edge
`0 - 1` and its one neighbor `y`. Removing `xy` isolates `x`, so the side of `x` holds only that
edge; both its ends `0` and `1` also lie on an edge of the other side (`0 - 2`, `1 - 2`), so the
width at `xy` is `2`. -/
private theorem triangle_infeasible : ¬ BranchwidthFeasible (triangle 1) := by
  classical
  rintro (hlen | ⟨m, T, τ, -, -, hinj, hleaf, hw⟩)
  · exact absurd hlen (by decide)
  set x := τ ⟨0, by decide⟩ with hx
  have hdeg : T.degree x = 1 := (hleaf x).2 ⟨_, rfl⟩
  obtain ⟨y, hxy, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).1 hdeg
  have only : ∀ j, (T.deleteEdges {s(x, y)}).Reachable x (τ j) → j = ⟨0, by decide⟩ := by
    intro j ⟨p⟩
    generalize hz : τ j = z at p
    cases p with
    | nil => exact hinj (hz.trans hx)
    | cons h _ =>
      rw [SimpleGraph.deleteEdges_adj] at h
      exact (h.2 (by rw [huniq _ h.1]; exact Set.mem_singleton _)).elim
  have sub : ({0, 1} : Finset ℕ) ⊆ (Finset.range 3).filter fun v =>
      (∃ j, (T.deleteEdges {s(x, y)}).Reachable x (τ j) ∧
        (v = ((triangle 1).2.1.get j).1 ∨ v = ((triangle 1).2.1.get j).2)) ∧
      (∃ j, ¬ (T.deleteEdges {s(x, y)}).Reachable x (τ j) ∧
        (v = ((triangle 1).2.1.get j).1 ∨ v = ((triangle 1).2.1.get j).2)) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_filter, Finset.mem_range]
    have r0 : (T.deleteEdges {s(x, y)}).Reachable x (τ ⟨0, by decide⟩) :=
      SimpleGraph.Reachable.refl _
    have n1 : ¬ (T.deleteEdges {s(x, y)}).Reachable x (τ ⟨1, by decide⟩) := fun h =>
      absurd (only _ h) (by decide)
    have n2 : ¬ (T.deleteEdges {s(x, y)}).Reachable x (τ ⟨2, by decide⟩) := fun h =>
      absurd (only _ h) (by decide)
    rcases hv with rfl | rfl
    · exact ⟨by decide, ⟨_, r0, Or.inl rfl⟩, ⟨_, n2, Or.inl rfl⟩⟩
    · exact ⟨by decide, ⟨_, r0, Or.inr rfl⟩, ⟨_, n1, Or.inl rfl⟩⟩
  have := (Finset.card_le_card sub).trans (hw x y hxy)
  simp at this

/-- Graphs with at most one edge have branchwidth `0` by convention: the single edge is accepted
with bound `0`, with no decomposition needed. -/
example : branchwidthDec (bitEncode ((2, [(0, 1)], 0) : BranchwidthInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 0) : BranchwidthInstance) := by unfold WellFormed; decide
  have hf : BranchwidthFeasible ((2, [(0, 1)], 0) : BranchwidthInstance) := Or.inl (by decide)
  simp [branchwidthDec, bitDecode_bitEncode, hw, hf]

/-- The decision problem rejects the triangle with bound `1`, a well-formed instance. -/
example : WellFormed (triangle 1) ∧ branchwidthDec (bitEncode (triangle 1)) = false :=
  ⟨by unfold WellFormed; decide, by simp [branchwidthDec, bitDecode_bitEncode, triangle_infeasible]⟩

/-- Malformed: the edge listed in both orientations. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : BranchwidthInstance) := by
  unfold WellFormed; decide

/-- Malformed: a self-loop. One list entry, so the feasibility predicate alone accepts it by the
at-most-one-edge clause; `WellFormed` rejects it. -/
example : BranchwidthFeasible ((1, [(0, 0)], 0) : BranchwidthInstance) ∧
    branchwidthDec (bitEncode ((1, [(0, 0)], 0) : BranchwidthInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 0) : BranchwidthInstance) := by unfold WellFormed; decide
  exact ⟨Or.inl (by decide), by simp [branchwidthDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : branchwidthDec [true] = false := by
  have h : bitDecode (α := BranchwidthInstance) [true] = none := rfl
  simp [branchwidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.Branchwidth
