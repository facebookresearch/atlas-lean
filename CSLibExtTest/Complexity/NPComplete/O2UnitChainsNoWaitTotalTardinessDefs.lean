/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : F3UnitChainsLateJobsInstance) :
    o2UnitChainsNoWaitTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ O2UnitChainsNoWaitTotalTardinessFeasible i := by
  simp [o2UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode]

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun i j => (i, j) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- No arcs form chains on any number of jobs. -/
private theorem chains_nil (n : ℕ) : F3UnitChainsLateJobs.ChainsWellFormed n [] :=
  ⟨List.nodup_nil, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩

/-- The single arc `0 → 1` forms a chain on two jobs. -/
private theorem chains_arc : F3UnitChainsLateJobs.ChainsWellFormed 2 [(0, 1)] :=
  ⟨by decide, by decide, by decide, by decide, acyclic_of_increasing _ (by decide)⟩

/-- A job's two unit operations start at different times, so it completes at `2` or later. -/
private theorem two_le {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n)
    (hj : Function.Injective fun k => σ k j) : 2 ≤ max (σ 0 j) (σ 1 j) + 1 := by
  have h : σ 0 j ≠ σ 1 j := hj.ne (show (0 : Fin 2) ≠ 1 by decide)
  omega

/-- One job runs its 2 unit operations back to back from time `0` and meets the bound:
accepted. -/
example : o2UnitChainsNoWaitTotalTardinessDec
    (bitEncode (([2], [], 0) : F3UnitChainsLateJobsInstance)) = true := by
  have hw : WellFormed (([2], [], 0) : F3UnitChainsLateJobsInstance) := chains_nil 1
  have hf : O2UnitChainsNoWaitTotalTardinessFeasible ([2], [], 0) := by
    refine ⟨![![0], ![1]], ?_, by decide, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o2UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode, hw, hf]

/-- Tardiness is truncated at `0`: the early job `0` does not offset job `1`, which completes at
time `2` at the earliest, after its due date `1`, so the well-formed instance is rejected. -/
example : WellFormed (([9, 1], [], 0) : F3UnitChainsLateJobsInstance) ∧
    o2UnitChainsNoWaitTotalTardinessDec
    (bitEncode (([9, 1], [], 0) : F3UnitChainsLateJobsInstance)) = false := by
  have hf : ¬ O2UnitChainsNoWaitTotalTardinessFeasible ([9, 1], [], 0) := by
    rintro ⟨σ, hS, -, hc⟩
    have hb := two_le σ ⟨1, by decide⟩ (hS.2.1 ⟨1, by decide⟩)
    have hl := (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ ⟨1, by decide⟩)).trans hc
    simp at hb hl
    omega
  exact ⟨chains_nil _, by simp [o2UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode, hf]⟩

/-- Without a chain, two jobs share the machines in a Latin square and both meet the bound. -/
example : O2UnitChainsNoWaitTotalTardinessFeasible ([2, 2], [], 0) := by
  refine ⟨![![0, 1], ![1, 0]], ?_, by decide, by decide⟩
  unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
    UnitFlowShopPrecedenceMakespan.Prec
  decide

/-- With the chain `0 → 1`, job `1` starts only after job `0` completes, so the bound fails:
the well-formed instance is rejected. -/
example : WellFormed (([2, 2], [(0, 1)], 0) : F3UnitChainsLateJobsInstance) ∧
    o2UnitChainsNoWaitTotalTardinessDec
    (bitEncode (([2, 2], [(0, 1)], 0) : F3UnitChainsLateJobsInstance)) = false := by
  have hf : ¬ O2UnitChainsNoWaitTotalTardinessFeasible ([2, 2], [(0, 1)], 0) := by
    rintro ⟨σ, hS, -, hc⟩
    have hp : ∀ k k' : Fin 2, σ k ⟨0, by decide⟩ + 1 ≤ σ k' ⟨1, by decide⟩ := fun k k' =>
      hS.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [UnitFlowShopPrecedenceMakespan.Prec]) k k'
    have hb := two_le σ ⟨0, by decide⟩ (hS.2.1 ⟨0, by decide⟩)
    have c0 : max (σ 0 ⟨0, by decide⟩) (σ 1 ⟨0, by decide⟩) + 1 ≤ σ 0 ⟨1, by decide⟩ := by
      have := hp 0 0; have := hp 1 0; omega
    have hl := (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ ⟨1, by decide⟩)).trans hc
    simp at hb c0 hl
    omega
  exact ⟨chains_arc, by simp [o2UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode, hf]⟩

/-- An arc naming a missing job is malformed, although no schedule ever reads it. -/
example : O2UnitChainsNoWaitTotalTardinessFeasible ([2], [(0, 5)], 0) ∧
    ¬ WellFormed (([2], [(0, 5)], 0) : F3UnitChainsLateJobsInstance) := by
  refine ⟨?_, ?_⟩
  · refine ⟨![![0], ![1]], ?_, by decide, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  rintro ⟨-, h, -⟩
  exact absurd (h (0, 5) (by simp)).2 (by decide)

/-- Starting the two operations at times `0` and `2` is an open-shop schedule, but the job
waits between them, which the no-wait condition rules out. -/
example : IsUnitOpenShopSchedule 2 1 [] ![![0], ![2]] ∧
    ¬ ∀ j : Fin 1, ![![0], ![2]] 0 j + 1 = ![![0], ![2]] 1 j ∨
      ![![0], ![2]] 1 j + 1 = ![![0], ![2]] 0 j := by
  refine ⟨?_, by decide⟩
  unfold IsUnitOpenShopSchedule UnitFlowShopPrecedenceMakespan.Prec
  decide

/-- A self-loop arc is a cycle, so it is malformed. -/
example : ¬ WellFormed (([2], [(0, 0)], 0) : F3UnitChainsLateJobsInstance) := fun h =>
  h.2.2.2.2 0 (Relation.TransGen.single (by simp))

/-- A lone continuation bit is a truncated instance encoding. -/
example : o2UnitChainsNoWaitTotalTardinessDec [true] = false := by
  have h : bitDecode (α := F3UnitChainsLateJobsInstance) [true] = none := rfl
  simp [o2UnitChainsNoWaitTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness
