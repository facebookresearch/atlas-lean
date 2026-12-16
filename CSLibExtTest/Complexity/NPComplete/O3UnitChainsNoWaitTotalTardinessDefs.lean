/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open O3UnitChainsNoWaitLateJobs (IsNoWaitSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : F3UnitChainsLateJobsInstance) :
    o3UnitChainsNoWaitTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ O3UnitChainsNoWaitTotalTardinessFeasible i := by
  simp [o3UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode]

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

/-- One job runs its 3 unit operations back to back from time `0` and meets the bound:
accepted. -/
example : o3UnitChainsNoWaitTotalTardinessDec
    (bitEncode (([3], [], 0) : F3UnitChainsLateJobsInstance)) = true := by
  have hw : WellFormed (([3], [], 0) : F3UnitChainsLateJobsInstance) := chains_nil 1
  have hf : O3UnitChainsNoWaitTotalTardinessFeasible ([3], [], 0) := by
    refine ⟨![0], ![![0], ![1], ![2]], ⟨?_, by decide⟩, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o3UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode, hw, hf]

/-- Tardiness is truncated at `0`: the early job `0` does not offset job `1`, which completes at
time `3` at the earliest, after its due date `2`, so the well-formed instance is rejected. -/
example : WellFormed (([9, 2], [], 0) : F3UnitChainsLateJobsInstance) ∧
    o3UnitChainsNoWaitTotalTardinessDec
    (bitEncode (([9, 2], [], 0) : F3UnitChainsLateJobsInstance)) = false := by
  have hf : ¬ O3UnitChainsNoWaitTotalTardinessFeasible ([9, 2], [], 0) := by
    rintro ⟨S, σ, ⟨hS, hw⟩, hc⟩
    have hl := (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ ⟨1, by decide⟩)).trans hc
    simp at hl
  exact ⟨chains_nil _, by simp [o3UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode, hf]⟩

/-- Without a chain, two jobs share the machines in a Latin square and both meet the bound. -/
example : O3UnitChainsNoWaitTotalTardinessFeasible ([3, 3], [], 0) := by
  refine ⟨![0, 0], ![![0, 1], ![1, 2], ![2, 0]], ⟨?_, by decide⟩, by decide⟩
  unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
    UnitFlowShopPrecedenceMakespan.Prec
  decide

/-- With the chain `0 → 1`, job `1` starts only after job `0` completes, so the bound fails:
the well-formed instance is rejected. -/
example : WellFormed (([3, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance) ∧
    o3UnitChainsNoWaitTotalTardinessDec
    (bitEncode (([3, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance)) = false := by
  have hf : ¬ O3UnitChainsNoWaitTotalTardinessFeasible ([3, 3], [(0, 1)], 0) := by
    rintro ⟨S, σ, ⟨hS, hw⟩, hc⟩
    have hp : ∀ k k' : Fin 3, σ k ⟨0, by decide⟩ + 1 ≤ σ k' ⟨1, by decide⟩ := fun k k' =>
      hS.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [UnitFlowShopPrecedenceMakespan.Prec]) k k'
    have hj : Function.Injective fun k => σ k ⟨0, by decide⟩ := hS.2.1 ⟨0, by decide⟩
    have h01 : σ 0 ⟨0, by decide⟩ ≠ σ 1 ⟨0, by decide⟩ := hj.ne (show (0 : Fin 3) ≠ 1 by decide)
    have h02 : σ 0 ⟨0, by decide⟩ ≠ σ 2 ⟨0, by decide⟩ := hj.ne (show (0 : Fin 3) ≠ 2 by decide)
    have h12 : σ 1 ⟨0, by decide⟩ ≠ σ 2 ⟨0, by decide⟩ := hj.ne (show (1 : Fin 3) ≠ 2 by decide)
    have p0 := hp 0 0; have p1 := hp 1 0; have p2 := hp 2 0
    have w0 := hw 0 ⟨0, by decide⟩; have w1 := hw 1 ⟨0, by decide⟩; have w2 :=
        hw 2 ⟨0, by decide⟩; have w := hw 0 ⟨1, by decide⟩
    have hl := (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ ⟨1, by decide⟩)).trans hc
    simp at h01 h02 h12 p0 p1 p2 w0 w1 w2 w hl
    omega
  exact ⟨chains_arc, by simp [o3UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode, hf]⟩

/-- An arc naming a missing job is malformed, although no schedule ever reads it. -/
example : O3UnitChainsNoWaitTotalTardinessFeasible ([3], [(0, 5)], 0) ∧
    ¬ WellFormed (([3], [(0, 5)], 0) : F3UnitChainsLateJobsInstance) := by
  refine ⟨?_, ?_⟩
  · refine ⟨![0], ![![0], ![1], ![2]], ⟨?_, by decide⟩, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  rintro ⟨-, h, -⟩
  exact absurd (h (0, 5) (by simp)).2 (by decide)

/-- Starting the three operations at times `0`, `1` and `3` is an open-shop schedule, but no
start time `S` puts all three in `[S, S + 3)`. -/
example : UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule 3 1 [] ![![0], ![1], ![3]] ∧
    ¬ ∃ S : Fin 1 → ℕ, IsNoWaitSchedule 3 1 [] S ![![0], ![1], ![3]] := by
  refine ⟨?_, ?_⟩
  · unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  · rintro ⟨S, -, hw⟩
    have h0 := hw 0 0
    have h2 := hw 2 0
    simp at h0 h2
    omega

/-- A self-loop arc is a cycle, so it is malformed. -/
example : ¬ WellFormed (([3], [(0, 0)], 0) : F3UnitChainsLateJobsInstance) := fun h =>
  h.2.2.2.2 0 (Relation.TransGen.single (by simp))

/-- A lone continuation bit is a truncated instance encoding. -/
example : o3UnitChainsNoWaitTotalTardinessDec [true] = false := by
  have h : bitDecode (α := F3UnitChainsLateJobsInstance) [true] = none := rfl
  simp [o3UnitChainsNoWaitTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness
