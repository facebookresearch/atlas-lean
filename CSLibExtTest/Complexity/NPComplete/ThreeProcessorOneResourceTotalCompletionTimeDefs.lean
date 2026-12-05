/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ResourceConstrainedScheduling (ResourceConstrainedSchedulingInstance Task req bound running)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ResourceConstrainedSchedulingInstance) :
    threeProcessorOneResourceTotalCompletionTimeDec (bitEncode i) = true ↔
      ThreeProcessorOneResourceScheduling.WellFormed i ∧
        ThreeProcessorOneResourceTotalCompletionTimeFeasible i := by
  simp [threeProcessorOneResourceTotalCompletionTimeDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := ResourceConstrainedSchedulingInstance

/-- If every task ends by `H`, the processor and resource limits at the times before `H` and the
total completion time bound give a feasible schedule. -/
private theorem feasible_of (i : Inst) (σ : Task i → ℕ) (H : ℕ) (hH : ∀ t, σ t + 1 ≤ H)
    (hsmall : ∀ u < H, (running i σ u).card ≤ i.1 ∧
      ∀ k < i.2.1, ∑ t ∈ running i σ u, req i t k ≤ bound i k)
    (hsum : ∑ t, (σ t + 1) ≤ i.2.2.2.2) :
    ThreeProcessorOneResourceTotalCompletionTimeFeasible i := by
  have hempty : ∀ u, ¬ u < H → running i σ u = ∅ := fun u hu =>
    Finset.filter_eq_empty_iff.2 fun t _ h => by have := hH t; omega
  refine ⟨σ, fun u => ?_, fun u k hk => ?_, hsum⟩
  · by_cases hu : u < H
    · exact (hsmall u hu).1
    · simp [hempty u hu]
  · by_cases hu : u < H
    · exact (hsmall u hu).2 k hk
    · simp [hempty u hu]

/-- Three processors, one resource of size `1`, tasks needing `1`, `0` and `0`, bound `3`. -/
private abbrev yes : Inst := (3, 1, [1], [[1], [0], [0]], 3)

/-- Three processors, one resource of size `1`, two tasks each needing `1`, bound `2`. -/
private abbrev no : Inst := (3, 1, [1], [[1], [1]], 2)

/-- All three tasks at time `0`: total completion time `3`. -/
private theorem yes_feasible : ThreeProcessorOneResourceTotalCompletionTimeFeasible yes :=
  feasible_of _ (fun _ => 0) 1 (by decide) (by decide) (by decide)

/-- The decision problem accepts `yes`. -/
example : threeProcessorOneResourceTotalCompletionTimeDec (bitEncode yes) = true := by
  have hw : ThreeProcessorOneResourceScheduling.WellFormed yes :=
    ⟨by unfold ResourceConstrainedScheduling.WellFormed; decide, rfl, rfl⟩
  simp [threeProcessorOneResourceTotalCompletionTimeDec, bitDecode_bitEncode, hw, yes_feasible]

/-- Total `2` puts both tasks at time `0`, where together they need `2` of the resource of size
`1`. -/
private theorem no_infeasible : ¬ ThreeProcessorOneResourceTotalCompletionTimeFeasible no := by
  rintro ⟨σ, -, hres, hsum⟩
  have hz : ∀ t, σ t = 0 := by
    change ∑ t : Fin 2, (σ t + 1) ≤ 2 at hsum
    rw [Fin.sum_univ_two] at hsum
    intro t
    fin_cases t <;> simp <;> omega
  have h := hres 0 0 (by decide)
  have : running no σ 0 = Finset.univ := by
    ext t
    simp [running, hz t]
  rw [this] at h
  revert h
  decide

/-- It rejects the well-formed instance `no`. -/
example : ThreeProcessorOneResourceScheduling.WellFormed no ∧
    threeProcessorOneResourceTotalCompletionTimeDec (bitEncode no) = false := by
  refine ⟨⟨by unfold ResourceConstrainedScheduling.WellFormed; decide, rfl, rfl⟩, ?_⟩
  simp [threeProcessorOneResourceTotalCompletionTimeDec, bitDecode_bitEncode, no_infeasible]

/-- The last component is the bound on total completion time, not a deadline: tasks may run at
times past it, as long as the total stays within it. -/
example : ThreeProcessorOneResourceTotalCompletionTimeFeasible
    ((3, 1, [1], [[1], [1]], 3) : Inst) :=
  feasible_of _ (fun t => t) 2 (by decide) (by decide) (by decide)

/-- One processor is not three: the instance is feasible, but malformed. -/
example : ThreeProcessorOneResourceTotalCompletionTimeFeasible ((1, 1, [1], [[1]], 1) : Inst) ∧
    ¬ ThreeProcessorOneResourceScheduling.WellFormed ((1, 1, [1], [[1]], 1) : Inst) :=
  ⟨feasible_of _ (fun _ => 0) 1 (by decide) (by decide) (by decide),
    fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorOneResourceTotalCompletionTimeDec [true] = false := by
  have h : bitDecode (α := ResourceConstrainedSchedulingInstance) [true] = none := rfl
  simp [threeProcessorOneResourceTotalCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime
