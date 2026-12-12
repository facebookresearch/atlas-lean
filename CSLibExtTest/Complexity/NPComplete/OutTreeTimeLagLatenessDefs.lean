/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OutTreeTimeLagLatenessDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OutTreeTimeLagLateness

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : OutTreeTimeLagLatenessInstance) :
    outTreeTimeLagLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ OutTreeTimeLagLatenessFeasible i := by
  simp [outTreeTimeLagLatenessDec, bitDecode_bitEncode]

/-- Two jobs `0 → 1` due at `5` and `d`, time lag `l`, maximum-lateness bound `0`. -/
private abbrev chain (d l : ℕ) : OutTreeTimeLagLatenessInstance :=
  ([(5, 0), (d, 0)], [(0, 1)], l, (0, 0))

/-- `chain d l` is a well-formed out-tree. -/
private theorem chain_wellFormed (d l : ℕ) : WellFormed (chain d l) := by
  have hp : ∀ a b : Job (chain d l), Prec (chain d l) a b ↔ (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b
    simp [Prec]
  refine ⟨by simp, { irrefl := fun a h => ?_, trans := fun a b c h1 h2 => ?_ }, ?_⟩
  · rw [hp] at h; omega
  · rw [hp] at h1 h2; omega
  · intro j a b ha hb
    have := (hp _ _).mp ha.1
    have := (hp _ _).mp hb.1
    exact Fin.ext (by omega)

/-- Job `1` starts `l` after job `0` completes. -/
private theorem chain_feasible : OutTreeTimeLagLatenessFeasible (chain 3 1) :=
  ⟨![0, 2], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Prec; decide, by unfold dueDate bound; decide⟩

/-- With lag `3`, job `1` starts at `4` or later and completes past its due date `3`. -/
private theorem chain_late : ¬ OutTreeTimeLagLatenessFeasible (chain 3 3) := by
  rintro ⟨σ, -, hlag, hL⟩
  have h01 := hlag ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec])
  have h1 := hL ⟨1, by decide⟩
  change σ _ + 1 + 3 ≤ σ _ at h01
  change ((σ _ + 1 : ℕ) : ℤ) - ((3 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at h1
  omega

/-- Without a lag, job `1` runs right after job `0` and is on time. -/
example : OutTreeTimeLagLatenessFeasible (chain 3 0) :=
  ⟨![0, 1], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Prec; decide, by unfold dueDate bound; decide⟩

/-- A negative bound: one job due at `2` completes at `1`, lateness `-1`. -/
example : OutTreeTimeLagLatenessFeasible ([(2, 0)], [], 0, (0, 1)) :=
  ⟨![0], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Prec; decide, by unfold dueDate bound; decide⟩

/-- The decision problem accepts the encoding of `chain 3 1`. -/
example : outTreeTimeLagLatenessDec (bitEncode (chain 3 1)) = true := by
  simp [outTreeTimeLagLatenessDec, bitDecode_bitEncode, chain_wellFormed, chain_feasible]

/-- It rejects the encoding of the well-formed instance `chain 3 3`. -/
example : WellFormed (chain 3 3) ∧ outTreeTimeLagLatenessDec (bitEncode (chain 3 3)) = false :=
  ⟨chain_wellFormed 3 3, by simp [outTreeTimeLagLatenessDec, bitDecode_bitEncode, chain_late]⟩

/-- Malformed: an in-tree, where job `2` has the two immediate predecessors `0` and `1`; the
instance is feasible. -/
example : OutTreeTimeLagLatenessFeasible
      (([(9, 0), (9, 0), (9, 0)], [(0, 2), (1, 2)], 0, (0, 0)) : OutTreeTimeLagLatenessInstance) ∧
    ¬ WellFormed
      (([(9, 0), (9, 0), (9, 0)], [(0, 2), (1, 2)], 0, (0, 0)) :
        OutTreeTimeLagLatenessInstance) := by
  refine ⟨⟨![0, 1, 2], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Prec; decide, by unfold dueDate bound; decide⟩, fun h => ?_⟩
  have := h.2.2 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (by unfold ImmediatePredecessor Prec; decide) (by unfold ImmediatePredecessor Prec; decide)
  exact absurd this (by decide)

/-- Malformed: a pair naming a missing job, or the cycle `0 → 1 → 0`. -/
example : ¬ WellFormed (([(5, 0)], [(0, 1)], 0, (0, 0)) : OutTreeTimeLagLatenessInstance) ∧
    ¬ WellFormed (([(5, 0), (5, 0)], [(0, 1), (1, 0)], 0, (0, 0)) :
      OutTreeTimeLagLatenessInstance) := by
  refine ⟨fun h => absurd (h.1 (0, 1) (by simp)).2 (by decide), fun h => ?_⟩
  have := h.2.1
  have h01 : Prec (([(5, 0), (5, 0)], [(0, 1), (1, 0)], 0, (0, 0)) :
      OutTreeTimeLagLatenessInstance) ⟨0, by decide⟩ ⟨1, by decide⟩ := by simp [Prec]
  have h10 : Prec (([(5, 0), (5, 0)], [(0, 1), (1, 0)], 0, (0, 0)) :
      OutTreeTimeLagLatenessInstance) ⟨1, by decide⟩ ⟨0, by decide⟩ := by simp [Prec]
  exact irrefl_of _ _ (_root_.trans_of _ h01 h10)

/-- A lone continuation bit is a truncated instance encoding. -/
example : outTreeTimeLagLatenessDec [true] = false := by
  have h : bitDecode (α := OutTreeTimeLagLatenessInstance) [true] = none := rfl
  simp [outTreeTimeLagLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.OutTreeTimeLagLateness
