/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

open TardyTasksUnitChains (TardyTasksUnitChainsInstance Task deadline Prec ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TardyTasksUnitChainsInstance) :
    twoProcessorUnitChainsLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitChainsLateJobsFeasible i := by
  simp [twoProcessorUnitChainsLateJobsDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := TardyTasksUnitChainsInstance

/-- If every task starts before `H` and at most two start at each time before `H`, at most two
start at every time. -/
private theorem starts_le (i : Inst) (σ : Task i → ℕ) (H : ℕ) (hH : ∀ t, σ t < H)
    (hsmall : ∀ u < H, (Finset.univ.filter fun t => σ t = u).card ≤ 2) :
    ∀ u, (Finset.univ.filter fun t => σ t = u).card ≤ 2 := by
  intro u
  by_cases hu : u < H
  · exact hsmall u hu
  · have : (Finset.univ.filter fun t => σ t = u) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun t _ h => by have := hH t; omega
    simp [this]

/-- Two unit jobs due at `1`, no precedence, no late job allowed. -/
private abbrev yes : Inst := ([1, 1], [], 0)

/-- Three unit jobs due at `1`, no precedence, no late job allowed. -/
private abbrev no : Inst := ([1, 1, 1], [], 0)

/-- The empty order is a strict order on any jobs. -/
private theorem empty_strict (d : List ℕ) (K : ℕ) :
    IsStrictOrder (Task ((d, [], K) : Inst)) (Prec ((d, [], K) : Inst)) :=
  { irrefl := by unfold Prec; simp, trans := by unfold Prec; simp }

/-- The empty order is well formed. -/
private theorem empty_wellFormed (d : List ℕ) (K : ℕ) : WellFormed ((d, [], K) : Inst) :=
  ⟨by simp, empty_strict d K, by unfold ImmediatePredecessor Prec; simp,
    by unfold ImmediatePredecessor Prec; simp⟩

/-- Both jobs at time `0`, on the two machines: nothing is late. -/
private theorem yes_feasible : TwoProcessorUnitChainsLateJobsFeasible yes :=
  ⟨fun _ => 0, starts_le _ _ 1 (by decide) (by decide), by unfold Prec; decide, by decide⟩

/-- The decision problem accepts `yes`; the bound `K = 0` is allowed. -/
example : twoProcessorUnitChainsLateJobsDec (bitEncode yes) = true := by
  simp [twoProcessorUnitChainsLateJobsDec, bitDecode_bitEncode, empty_wellFormed, yes_feasible]

/-- With no late job every job runs at time `0`, but at most two jobs start at a time. -/
private theorem no_infeasible : ¬ TwoProcessorUnitChainsLateJobsFeasible no := by
  rintro ⟨σ, hcap, -, hlate⟩
  have e : ∀ t, deadline no t = 1 := by decide
  have hz : ∀ t, σ t = 0 := by
    intro t
    by_contra h
    have hmem : t ∈ Finset.univ.filter fun t => deadline no t < σ t + 1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
      omega
    have := Finset.card_pos.2 ⟨t, hmem⟩
    have hK : no.2.2 = 0 := rfl
    omega
  have h := hcap 0
  rw [Finset.filter_true_of_mem fun t _ => hz t] at h
  revert h
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ twoProcessorUnitChainsLateJobsDec (bitEncode no) = false :=
  ⟨empty_wellFormed _ _,
    by simp [twoProcessorUnitChainsLateJobsDec, bitDecode_bitEncode, no_infeasible]⟩

/-- Due dates are arbitrary: a job due at `0` is late, and the bound `1` allows it. -/
example : twoProcessorUnitChainsLateJobsDec (bitEncode (([0], [], 1) : Inst)) = true := by
  have hf : TwoProcessorUnitChainsLateJobsFeasible (([0], [], 1) : Inst) :=
    ⟨fun _ => 0, starts_le _ _ 1 (by decide) (by decide), by unfold Prec; decide, by decide⟩
  simp [twoProcessorUnitChainsLateJobsDec, bitDecode_bitEncode, empty_wellFormed, hf]

/-- Three jobs in the out-tree `0 < 1`, `0 < 2`, due at `5`, bound `0`. -/
private abbrev tree : Inst := ([5, 5, 5], [(0, 1), (0, 2)], 0)

/-- Job `0` has two immediate successors, so the order is not a set of chains: the instance is
feasible (`0` at time `0`, `1`, `2` at time `1`) but malformed. -/
example : TwoProcessorUnitChainsLateJobsFeasible tree ∧ ¬ WellFormed tree := by
  refine ⟨⟨fun t => if (t : ℕ) = 0 then 0 else 1, starts_le _ _ 2 (by decide) (by decide),
    by unfold Prec; decide, by decide⟩, fun h => ?_⟩
  exact absurd (h.2.2.2 0 1 2 (by unfold ImmediatePredecessor Prec; decide)
    (by unfold ImmediatePredecessor Prec; decide)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitChainsLateJobsDec [true] = false := by
  have h : bitDecode (α := TardyTasksUnitChainsInstance) [true] = none := rfl
  simp [twoProcessorUnitChainsLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs
