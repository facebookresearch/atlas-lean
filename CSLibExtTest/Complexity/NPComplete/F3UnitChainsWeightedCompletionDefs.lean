/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open F3UnitChainsLateJobs (ChainsWellFormed IsSchedule)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : F3UnitChainsWeightedCompletionInstance) :
    f3UnitChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ F3UnitChainsWeightedCompletionFeasible i := by
  simp [f3UnitChainsWeightedCompletionDec, bitDecode_bitEncode]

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
private theorem chains_nil (n : ℕ) : ChainsWellFormed n [] :=
  ⟨List.nodup_nil, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩

/-- The single arc `0 → 1` forms a chain on two jobs. -/
private theorem chains_arc : ChainsWellFormed 2 [(0, 1)] :=
  ⟨by decide, by decide, by decide, by decide, acyclic_of_increasing _ (by decide)⟩

/-- A summand of a sum of naturals is at most the sum. -/
private theorem le_sum {n : ℕ} (f : Fin n → ℕ) (a : Fin n) : f a ≤ ∑ j, f j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

/-- Two different summands of a sum of naturals add up to at most the sum. -/
private theorem pair_le_sum {n : ℕ} (f : Fin n → ℕ) (a b : Fin n) (h : a ≠ b) :
    f a + f b ≤ ∑ j, f j := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- One job of weight `1` completes at `3`: accepted with `K = 3`. -/
example : f3UnitChainsWeightedCompletionDec
    (bitEncode (([1], [], 3) : F3UnitChainsWeightedCompletionInstance)) = true := by
  have hw : WellFormed (([1], [], 3) : F3UnitChainsWeightedCompletionInstance) := chains_nil 1
  have hf : F3UnitChainsWeightedCompletionFeasible ([1], [], 3) :=
    ⟨![![0, 1, 2]], by unfold IsSchedule; decide, by decide⟩
  simp [f3UnitChainsWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

/-- A job of weight `0` adds nothing, so `K = 0` is met. -/
example : F3UnitChainsWeightedCompletionFeasible ([0], [], 0) :=
  ⟨![![0, 1, 2]], by unfold IsSchedule; decide, by decide⟩

/-- One job of weight `1` completes at `3` at the earliest, above `K = 2`. -/
private theorem one_heavy : ¬ F3UnitChainsWeightedCompletionFeasible ([1], [], 2) := by
  rintro ⟨S, hS, hc⟩
  have h0 := hS.1 ⟨0, by decide⟩
  have hs := (le_sum _ ⟨0, by decide⟩).trans hc
  simp at h0 hs
  omega

/-- The decision problem rejects the well-formed one-job instance with `K = 2`. -/
example : WellFormed (([1], [], 2) : F3UnitChainsWeightedCompletionInstance) ∧
    f3UnitChainsWeightedCompletionDec
      (bitEncode (([1], [], 2) : F3UnitChainsWeightedCompletionInstance)) = false :=
  ⟨chains_nil 1, by simp [f3UnitChainsWeightedCompletionDec, bitDecode_bitEncode, one_heavy]⟩

/-- Two unit-weight jobs complete at `3` and `4` without a chain, total `7`. -/
example : F3UnitChainsWeightedCompletionFeasible ([1, 1], [], 7) :=
  ⟨![![0, 1, 2], ![1, 2, 3]], by unfold IsSchedule; decide, by decide⟩

/-- With the chain `0 → 1` the jobs complete at `3` and `6` at the earliest, total `9 > 7`. -/
private theorem chained_heavy :
    ¬ F3UnitChainsWeightedCompletionFeasible ([1, 1], [(0, 1)], 7) := by
  rintro ⟨S, hS, hc⟩
  have h0 := hS.1 ⟨0, by decide⟩
  have h1 := hS.1 ⟨1, by decide⟩
  have h01 := hS.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hs := (pair_le_sum _ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).trans hc
  simp at h0 h1 h01 hs
  omega

/-- The decision problem rejects the well-formed chained instance with `K = 7`. -/
example : WellFormed (([1, 1], [(0, 1)], 7) : F3UnitChainsWeightedCompletionInstance) ∧
    f3UnitChainsWeightedCompletionDec
      (bitEncode (([1, 1], [(0, 1)], 7) : F3UnitChainsWeightedCompletionInstance)) = false :=
  ⟨chains_arc, by simp [f3UnitChainsWeightedCompletionDec, bitDecode_bitEncode, chained_heavy]⟩

/-- A repeated arc is malformed, although the schedule meets the bound. -/
example : F3UnitChainsWeightedCompletionFeasible ([1, 1], [(0, 1), (0, 1)], 9) ∧
    ¬ WellFormed (([1, 1], [(0, 1), (0, 1)], 9) : F3UnitChainsWeightedCompletionInstance) := by
  refine ⟨⟨![![0, 1, 2], ![3, 4, 5]], by unfold IsSchedule; decide, by decide⟩, ?_⟩
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : f3UnitChainsWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := F3UnitChainsWeightedCompletionInstance) [true] = none := rfl
  simp [f3UnitChainsWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion
