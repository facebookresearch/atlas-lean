/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleCopyFileAllocationDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipleCopyFileAllocation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, usage `1` and storage cost `5` each, bound `K`. -/
private abbrev pair (K : ℕ) : MultipleCopyFileAllocationInstance :=
  (2, [(0, 1)], [(1, 5), (1, 5)], K)

/-- Two vertices with no edge, usage and storage cost `1` each, bound `1`. -/
private abbrev apart : MultipleCopyFileAllocationInstance := (2, [], [(1, 1), (1, 1)], 1)

example (i : MultipleCopyFileAllocationInstance) :
    multipleCopyFileAllocationDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipleCopyFileAllocationFeasible i := by
  simp [multipleCopyFileAllocationDec, bitDecode_bitEncode]

private theorem pair_adj : (Graph (pair 6)).Adj ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- One copy at vertex `0` serves vertex `1` at distance `1`: cost `5 + 1 = 6`. -/
private theorem pair_feasible : MultipleCopyFileAllocationFeasible (pair 6) := by
  have hd : (Graph (pair 6)).dist 1 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr pair_adj
  refine ⟨{⟨0, by decide⟩}, fun _ => ⟨0, by decide⟩, fun v => ⟨by simp, ?_⟩, ?_⟩
  · fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact pair_adj.reachable
  · simp [Fin.sum_univ_two, storage, usage, hd]

/-- In a graph without edges a vertex reaches only itself. -/
private theorem apart_reachable (u v : Fin 2) (h : (Graph apart).Reachable u v) : u = v := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- Each of two unreachable vertices needs its own copy: storage `2` exceeds the bound `1`. -/
private theorem apart_infeasible : ¬ MultipleCopyFileAllocationFeasible apart := by
  rintro ⟨V', c, hc, hK⟩
  have h0 : (⟨0, by decide⟩ : Fin 2) ∈ V' := by
    have := hc ⟨0, by decide⟩; rw [← apart_reachable _ _ this.2] at this; exact this.1
  have h1 : (⟨1, by decide⟩ : Fin 2) ∈ V' := by
    have := hc ⟨1, by decide⟩; rw [← apart_reachable _ _ this.2] at this; exact this.1
  have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 2)) ⊆ V' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hs : 2 ≤ ∑ x ∈ V', storage apart x :=
    (show 2 = ∑ x ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 2)), storage apart x by
      decide).le.trans (Finset.sum_le_sum_of_subset hsub)
  change _ + _ ≤ 1 at hK
  omega

/-- The decision problem accepts the encoding of `pair 6`. -/
example : multipleCopyFileAllocationDec (bitEncode (pair 6)) = true := by
  have hw : WellFormed (pair 6) := by unfold WellFormed; decide
  simp [multipleCopyFileAllocationDec, bitDecode_bitEncode, hw, pair_feasible]

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : WellFormed apart ∧ multipleCopyFileAllocationDec (bitEncode apart) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [multipleCopyFileAllocationDec, bitDecode_bitEncode, apart_infeasible]

/-- Malformed: an edge listed in both orientations. -/
example :
    ¬ WellFormed ((2, [(0, 1), (1, 0)], [(1, 1), (1, 1)], 3) : MultipleCopyFileAllocationInstance) := by
  unfold WellFormed; decide

/-- Malformed: a loop. -/
example : ¬ WellFormed ((1, [(0, 0)], [(1, 1)], 3) : MultipleCopyFileAllocationInstance) := by
  unfold WellFormed; decide

/-- Malformed: a missing cost pair. -/
example : ¬ WellFormed ((2, [], [(1, 1)], 3) : MultipleCopyFileAllocationInstance) := by
  unfold WellFormed; decide

/-- Malformed: a usage `0`, or the bound `0`. -/
example : ¬ WellFormed ((1, [], [(0, 1)], 3) : MultipleCopyFileAllocationInstance) ∧
    ¬ WellFormed ((1, [], [(1, 1)], 0) : MultipleCopyFileAllocationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleCopyFileAllocationDec [true] = false := by
  have h : bitDecode (α := MultipleCopyFileAllocationInstance) [true] = none := rfl
  simp [multipleCopyFileAllocationDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleCopyFileAllocation
