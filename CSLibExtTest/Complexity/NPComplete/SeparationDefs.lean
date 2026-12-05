/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SeparationDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.Separation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Bandwidth (BandwidthInstance)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BandwidthInstance) :
    separationDec (bitEncode i) = true ↔ WellFormed i ∧ SeparationFeasible i := by
  simp [separationDec, bitDecode_bitEncode]

/-- Two vertices joined by an edge, with bound `K`. -/
private abbrev edge (K : ℕ) : BandwidthInstance := (2, [(0, 1)], K)

/-- Three vertices with the single edge `0 - 1`, and bound `K`. -/
private abbrev edgePlus (K : ℕ) : BandwidthInstance := (3, [(0, 1)], K)

/-- The layout `[0, 2, 1]` puts the ends of the edge `0 - 1` two places apart. -/
example : Nat.dist ([0, 2, 1].idxOf 0) ([0, 2, 1].idxOf 1) = 2 := by decide

/-- The layout `[0, 2, 1]` separates the edge by more than `1`; the decision problem accepts the
instance with bound `1`. -/
example : separationDec (bitEncode (edgePlus 1)) = true := by
  have hw : WellFormed (edgePlus 1) := ⟨by unfold Bandwidth.WellFormed; decide, by decide⟩
  have hf : SeparationFeasible (edgePlus 1) := ⟨[0, 2, 1], by decide, by decide⟩
  simp [separationDec, bitDecode_bitEncode, hw, hf]

/-- In every layout of two vertices the ends of the edge are adjacent, at distance `1`. -/
private theorem edge_one_infeasible : ¬ SeparationFeasible (edge 1) := by
  rintro ⟨perm, hp, h⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (by simpa using hp.length_eq)
  have hn : [a, b].Nodup := hp.nodup_iff.2 (List.nodup_range)
  have ha : a ∈ List.range 2 := hp.subset (by simp)
  have hb : b ∈ List.range 2 := hp.subset (by simp)
  have he := h (0, 1) (by simp)
  simp only [List.mem_range] at ha hb
  interval_cases a <;> interval_cases b <;> revert he hn <;> decide

/-- The decision problem rejects the well-formed edge with bound `1`. -/
example : WellFormed (edge 1) ∧ separationDec (bitEncode (edge 1)) = false :=
  ⟨⟨by unfold Bandwidth.WellFormed; decide, by decide⟩,
    by simp [separationDec, bitDecode_bitEncode, edge_one_infeasible]⟩

/-- Malformed: the bound `0`. Every layout separates the edge by more than `0`, so the
feasibility predicate accepts it; the clause `0 < K` rejects it. -/
example : SeparationFeasible (edge 0) ∧ separationDec (bitEncode (edge 0)) = false := by
  have hw : ¬ WellFormed (edge 0) := fun h => absurd h.2 (by decide)
  exact ⟨⟨[0, 1], by decide, by decide⟩, by simp [separationDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the parent's simple-edge-list condition still applies (a loop). -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : BandwidthInstance) := fun h =>
  absurd h.1 (by unfold Bandwidth.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : separationDec [true] = false := by
  have h : bitDecode (α := BandwidthInstance) [true] = none := rfl
  simp [separationDec, h]

end MetaMathlibExt.Complexity.NPComplete.Separation
