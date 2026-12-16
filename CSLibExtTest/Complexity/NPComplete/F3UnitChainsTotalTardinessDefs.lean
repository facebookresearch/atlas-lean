/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.F3UnitChainsTotalTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open F3UnitChainsLateJobs (IsSchedule)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : F3UnitChainsTotalTardinessInstance) :
    f3UnitChainsTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ F3UnitChainsTotalTardinessFeasible i := by
  simp [f3UnitChainsTotalTardinessDec, bitDecode_bitEncode]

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

/-- A summand of a sum of naturals is at most the sum. -/
private theorem le_sum {n : ℕ} (f : Fin n → ℕ) (a : Fin n) : f a ≤ ∑ j, f j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)


/-- One job with due date `3` completes on time: total tardiness `0`, accepted with `K = 0`. -/
example : f3UnitChainsTotalTardinessDec
    (bitEncode (([3], [], 0) : F3UnitChainsTotalTardinessInstance)) = true := by
  have hw : WellFormed (([3], [], 0) : F3UnitChainsTotalTardinessInstance) := chains_nil 1
  have hf : F3UnitChainsTotalTardinessFeasible ([3], [], 0) :=
    ⟨![![0, 1, 2]], by unfold IsSchedule; decide, by decide⟩
  simp [f3UnitChainsTotalTardinessDec, bitDecode_bitEncode, hw, hf]

/-- Tardiness is truncated at `0`: a job due at `10` that completes at `3` adds nothing. -/
example : F3UnitChainsTotalTardinessFeasible ([10], [], 0) :=
  ⟨![![0, 1, 2]], by unfold IsSchedule; decide, by decide⟩

/-- One job due at `2` completes at `3` at the earliest: tardiness at least `1 > 0`. -/
private theorem one_tardy : ¬ F3UnitChainsTotalTardinessFeasible ([2], [], 0) := by
  rintro ⟨S, hS, hc⟩
  have h0 := hS.1 ⟨0, by decide⟩
  have hs := (le_sum _ ⟨0, by decide⟩).trans hc
  simp at h0 hs
  omega

/-- The decision problem rejects the well-formed one-job instance with due date `2` and
`K = 0`. -/
example : WellFormed (([2], [], 0) : F3UnitChainsTotalTardinessInstance) ∧
    f3UnitChainsTotalTardinessDec
      (bitEncode (([2], [], 0) : F3UnitChainsTotalTardinessInstance)) = false :=
  ⟨chains_nil 1, by simp [f3UnitChainsTotalTardinessDec, bitDecode_bitEncode, one_tardy]⟩

/-- With the chain `0 → 1` and due dates `3, 4`, job `1` completes at `6` at the earliest:
tardiness at least `2 > 1`. -/
private theorem chained_tardy : ¬ F3UnitChainsTotalTardinessFeasible ([3, 4], [(0, 1)], 1) := by
  rintro ⟨S, hS, hc⟩
  have h0 := hS.1 ⟨0, by decide⟩
  have h1 := hS.1 ⟨1, by decide⟩
  have h01 := hS.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hs := (le_sum _ ⟨1, by decide⟩).trans hc
  simp at h0 h1 h01 hs
  omega

/-- The decision problem rejects the well-formed chained instance with `K = 1`; without the
chain the jobs finish on time. -/
example : F3UnitChainsTotalTardinessFeasible ([3, 4], [], 0) ∧
    WellFormed (([3, 4], [(0, 1)], 1) : F3UnitChainsTotalTardinessInstance) ∧
    f3UnitChainsTotalTardinessDec
      (bitEncode (([3, 4], [(0, 1)], 1) : F3UnitChainsTotalTardinessInstance)) = false :=
  ⟨⟨![![0, 1, 2], ![1, 2, 3]], by unfold IsSchedule; decide, by decide⟩, chains_arc,
    by simp [f3UnitChainsTotalTardinessDec, bitDecode_bitEncode, chained_tardy]⟩

/-- A job with two immediate successors is malformed, although it has an on-time schedule. -/
example : F3UnitChainsTotalTardinessFeasible ([9, 9, 9], [(0, 1), (0, 2)], 0) ∧
    ¬ WellFormed (([9, 9, 9], [(0, 1), (0, 2)], 0) : F3UnitChainsTotalTardinessInstance) := by
  refine ⟨⟨![![0, 1, 2], ![3, 4, 5], ![4, 5, 6]], by unfold IsSchedule; decide, by decide⟩, ?_⟩
  rintro ⟨-, -, h, -⟩
  exact absurd (h (0, 1) (by simp) (0, 2) (by simp) rfl) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : f3UnitChainsTotalTardinessDec [true] = false := by
  have h : bitDecode (α := F3UnitChainsTotalTardinessInstance) [true] = none := rfl
  simp [f3UnitChainsTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness
