/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleCopyFileAllocationUniformCostsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultipleCopyFileAllocationUniformCosts

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MultipleCopyFileAllocation
  (MultipleCopyFileAllocationInstance usage storage MultipleCopyFileAllocationFeasible Graph)

/-- One vertex with usage and storage cost `1`, bound `1`. -/
private abbrev single : MultipleCopyFileAllocationInstance := (1, [], [(1, 1)], 1)

/-- Two vertices with no edge, usage and storage cost `1` each, bound `1`. -/
private abbrev apart : MultipleCopyFileAllocationInstance := (2, [], [(1, 1), (1, 1)], 1)

example (i : MultipleCopyFileAllocationInstance) :
    multipleCopyFileAllocationUniformCostsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipleCopyFileAllocationFeasible i := by
  simp [multipleCopyFileAllocationUniformCostsDec, bitDecode_bitEncode]

/-- A copy at the only vertex costs its storage `1`. -/
private theorem single_feasible : MultipleCopyFileAllocationFeasible single :=
  ⟨{⟨0, by decide⟩}, id, fun v => ⟨by simp [Subsingleton.elim v ⟨0, by decide⟩], .refl _⟩,
    by simp [storage, usage]⟩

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

/-- The decision problem accepts the encoding of `single`. -/
example : multipleCopyFileAllocationUniformCostsDec (bitEncode single) = true := by
  have hw : WellFormed single := by
    unfold WellFormed MultipleCopyFileAllocation.WellFormed usage storage; decide
  simp [multipleCopyFileAllocationUniformCostsDec, bitDecode_bitEncode, hw, single_feasible]

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : WellFormed apart ∧ multipleCopyFileAllocationUniformCostsDec (bitEncode apart) = false := by
  refine ⟨by unfold WellFormed MultipleCopyFileAllocation.WellFormed usage storage; decide, ?_⟩
  simp [multipleCopyFileAllocationUniformCostsDec, bitDecode_bitEncode, apart_infeasible]

/-- Storage costs `1` and `2` are well formed for the parent problem but not uniform. -/
example : MultipleCopyFileAllocation.WellFormed
      ((2, [(0, 1)], [(1, 1), (1, 2)], 3) : MultipleCopyFileAllocationInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], [(1, 1), (1, 2)], 3) : MultipleCopyFileAllocationInstance) := by
  unfold WellFormed MultipleCopyFileAllocation.WellFormed usage storage; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleCopyFileAllocationUniformCostsDec [true] = false := by
  have h : bitDecode (α := MultipleCopyFileAllocationInstance) [true] = none := rfl
  simp [multipleCopyFileAllocationUniformCostsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleCopyFileAllocationUniformCosts
