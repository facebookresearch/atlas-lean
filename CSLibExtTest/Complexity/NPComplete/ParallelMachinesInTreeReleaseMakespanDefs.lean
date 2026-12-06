/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParallelMachinesInTreeReleaseMakespanDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesInTreeReleaseMakespan

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance Task taskLength
  Prec running)
open PrecedenceConstrainedSchedulingOpposingForests (ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ParallelMachinesInTreeReleaseMakespanInstance) :
    parallelMachinesInTreeReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ ParallelMachinesInTreeReleaseMakespanFeasible i := by
  simp [parallelMachinesInTreeReleaseMakespanDec, bitDecode_bitEncode]

/-- At most one of two unit tasks runs at any time when they start at `0` and `1`. -/
private theorem staggered (arcs : List (ℕ × ℕ)) (D u : ℕ) :
    (running ([1, 1], 1, arcs, D) ![0, 1] u).card ≤ 1 := by
  show (running ([1, 1], 1, [], 0) ![0, 1] u).card ≤ 1
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- The chain `0 → 1` of two unit jobs on one machine, bound `K`, release dates `r`. -/
private abbrev chain (K : ℕ) (r : List ℕ) : ParallelMachinesInTreeReleaseMakespanInstance :=
  (([1, 1], 1, [(0, 1)], K), r)

/-- Arcs that increase the task index admit no cycle, so they give a strict order. -/
private theorem strictOrder_of_lt (i : PrecedenceConstrainedSchedulingInstance)
    (h : ∀ a ∈ i.2.2.1, a.1 < a.2) (h2 : ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 ≠ b.1) :
    IsStrictOrder (Task i) (Prec i) where
  irrefl _ ha := absurd (h _ ha) (lt_irrefl _)
  trans _ _ _ hab hbc := absurd rfl (h2 _ hab _ hbc)

/-- The chain is a well-formed in-tree instance for every bound `K > 0`. -/
private theorem chain_wf (K : ℕ) (hK : 0 < K) : WellFormed (chain K [0, 0]) := by
  refine ⟨⟨by simp, Nat.one_pos, by simp, strictOrder_of_lt _ (by simp) (by simp), hK⟩,
    rfl, fun t a b ha hb => ?_⟩
  have h1 := ha.1
  have h2 := hb.1
  simp [Prec] at h1 h2
  exact Fin.ext (by omega)

/-- The chain runs at times `0` and `1`, within `K = 2`: accepted. -/
example : parallelMachinesInTreeReleaseMakespanDec (bitEncode (chain 2 [0, 0])) = true := by
  have hf : ParallelMachinesInTreeReleaseMakespanFeasible (chain 2 [0, 0]) :=
    ⟨![0, 1], staggered _ _, fun t => by fin_cases t <;> simp [releaseDate],
      by unfold Prec taskLength; decide, by unfold taskLength; decide⟩
  simp [parallelMachinesInTreeReleaseMakespanDec, bitDecode_bitEncode, chain_wf 2 (by decide), hf]

/-- With release dates `1` and `0`, job `0` starts at `1` and job `1` at `2`, so the bound `2`
fails: the well-formed instance is rejected. -/
example : WellFormed (chain 2 [1, 0]) ∧
    parallelMachinesInTreeReleaseMakespanDec (bitEncode (chain 2 [1, 0])) = false := by
  have hf : ¬ ParallelMachinesInTreeReleaseMakespanFeasible (chain 2 [1, 0]) := by
    rintro ⟨σ, -, hr, hP, hK⟩
    have r0 := hr 0
    have p := hP 0 1 (by simp [Prec])
    have k := hK 1
    simp [releaseDate, taskLength] at r0 p k
    omega
  refine ⟨?_, by simp [parallelMachinesInTreeReleaseMakespanDec, bitDecode_bitEncode, hf]⟩
  obtain ⟨h1, -, h3⟩ := chain_wf 2 (by decide)
  exact ⟨h1, rfl, h3⟩

/-- A missing release date reads as `0`. -/
example : releaseDate (chain 2 [5]) 1 = 0 := rfl

/-- One listed release date for two jobs is malformed, although the schedule `0, 1` meets the
bound `2`. -/
example : ParallelMachinesInTreeReleaseMakespanFeasible (chain 2 [0]) ∧
    ¬ WellFormed (chain 2 [0]) :=
  ⟨⟨![0, 1], staggered _ _, fun t => by fin_cases t <;> simp [releaseDate],
      by unfold Prec taskLength; decide, by unfold taskLength; decide⟩,
    fun h => absurd h.2.1 (by decide)⟩

/-- Processing times are unit only under `WellFormed`: one job of length `2` meets the bound `2`
but is malformed. -/
example : ParallelMachinesInTreeReleaseMakespanFeasible (([2], 1, [], 2), [0]) ∧
    ¬ WellFormed ((([2], 1, [], 2), [0]) : ParallelMachinesInTreeReleaseMakespanInstance) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), fun t => by simp [releaseDate],
      by unfold Prec; decide, by unfold taskLength; decide⟩,
    fun h => absurd (h.1.1 2 (by simp)) (by decide)⟩

/-- Job `0` with the two immediate successors `1` and `2` is no in-tree, so it is malformed,
although two machines run the three jobs by `2`. -/
example : ParallelMachinesInTreeReleaseMakespanFeasible
      (([1, 1, 1], 2, [(0, 1), (0, 2)], 2), [0, 0, 0]) ∧
    ¬ WellFormed ((([1, 1, 1], 2, [(0, 1), (0, 2)], 2), [0, 0, 0]) :
      ParallelMachinesInTreeReleaseMakespanInstance) := by
  refine ⟨⟨![0, 1, 1], fun u => ?_, fun t => by fin_cases t <;> simp [releaseDate],
    by unfold Prec taskLength; decide, by unfold taskLength; decide⟩, fun h => ?_⟩
  · rcases (show u = 0 ∨ u = 1 ∨ 2 ≤ u by omega) with rfl | rfl | hu
    · decide
    · decide
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
        (Nat.zero_le _)
      fin_cases t <;> simp [taskLength] <;> omega
  · have hi : ∀ b : Fin 3, b ≠ 0 → ImmediatePredecessor ([1, 1, 1], 2, [(0, 1), (0, 2)], 2) 0 b :=
      fun b hb => ⟨by fin_cases b <;> simp_all [Prec], fun c ⟨h1, h2⟩ => by
        fin_cases b <;> fin_cases c <;> simp_all [Prec]⟩
    exact absurd (h.2.2 0 1 2 (hi 1 (by decide)) (hi 2 (by decide))) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : parallelMachinesInTreeReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := ParallelMachinesInTreeReleaseMakespanInstance) [true] = none := rfl
  simp [parallelMachinesInTreeReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesInTreeReleaseMakespan
