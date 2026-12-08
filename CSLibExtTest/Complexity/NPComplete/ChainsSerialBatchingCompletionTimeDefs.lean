/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs, the chain `0 → 1`, set-up time `1`, and bound `K`. -/
private abbrev chain (K : ℕ) : ChainsSerialBatchingCompletionTimeInstance :=
  ([1, 1], [(0, 1)], 1, K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ChainsSerialBatchingCompletionTimeInstance) :
    chainsSerialBatchingCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ ChainsSerialBatchingCompletionTimeFeasible i := by
  simp [chainsSerialBatchingCompletionTimeDec, bitDecode_bitEncode]

/-- One set-up per nonempty batch up to the job's own: in separate batches job `1` completes at
`2 · 1 + 2 = 4`; in one shared batch both complete at `1 + 2 = 3`. -/
example : completionTime (chain 6) (fun j => j.1) ⟨1, by decide⟩ = 4 ∧
    completionTime (chain 6) (fun _ => 0) ⟨0, by decide⟩ = 3 ∧
    completionTime (chain 6) (fun j => 5 * j.1) ⟨0, by decide⟩ = 2 := by
  decide

/-- Immediate predecessors skip implied pairs: with `0 → 1 → 2` and `0 → 2`, job `0` is not an
immediate predecessor of job `2`. -/
example : ¬ ImmediatePredecessor (([1, 1, 1], [(0, 1), (1, 2), (0, 2)], 1, 9) :
      ChainsSerialBatchingCompletionTimeInstance) ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    ImmediatePredecessor (([1, 1, 1], [(0, 1), (1, 2), (0, 2)], 1, 9) :
      ChainsSerialBatchingCompletionTimeInstance) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  unfold ImmediatePredecessor Prec; decide

/-- The chain `0 → 1` is a strict order of chains. -/
private theorem chain_wellFormed (K : ℕ) (hK : K = 6 ∨ K = 4) : WellFormed (chain K) := by
  rcases hK with rfl | rfl <;>
  · refine ⟨by decide, { irrefl := ?_, trans := ?_ }, ?_, ?_⟩
    · unfold Prec; decide
    · unfold Prec; decide
    · unfold ImmediatePredecessor Prec; decide
    · unfold ImmediatePredecessor Prec; decide

/-- Every batching completes each job at its batch's set-up plus its own processing time or
later. -/
private theorem le_completionTime (K : ℕ) (β : Job (chain K) → ℕ) (j : Job (chain K)) :
    1 + 1 ≤ completionTime (chain K) β j := by
  unfold completionTime
  have hc : 1 ≤ ((Finset.univ.image β).filter fun b => b ≤ β j).card :=
    Finset.card_pos.mpr ⟨β j, by simp⟩
  have hs : processingTime (chain K) j ≤
      ∑ j' ∈ Finset.univ.filter (fun j' => β j' ≤ β j), processingTime (chain K) j' :=
    Finset.single_le_sum (f := processingTime (chain K)) (fun _ _ => Nat.zero_le _) (by simp)
  have hp : processingTime (chain K) j = 1 := by
    unfold processingTime; fin_cases j <;> rfl
  change 1 * _ + _ ≥ 2
  omega

/-- A job in the last batch waits for both processing times. -/
private theorem two_le_sum (K : ℕ) (β : Job (chain K) → ℕ) (j : Job (chain K))
    (h : ∀ j', β j' ≤ β j) :
    1 + 2 ≤ completionTime (chain K) β j := by
  unfold completionTime
  have hc : 1 ≤ ((Finset.univ.image β).filter fun b => b ≤ β j).card :=
    Finset.card_pos.mpr ⟨β j, by simp⟩
  rw [Finset.filter_true_of_mem fun j' _ => h j']
  have hsum : ∑ j' : Job (chain K), processingTime (chain K) j' = 2 := by
    change ∑ j' : Fin 2, processingTime (chain K) j' = 2
    rw [Fin.sum_univ_two]; rfl
  change 1 * _ + ∑ j' : Job (chain K), processingTime (chain K) j' ≥ 3
  omega

/-- One shared batch: both jobs complete at `3`, total `6`. -/
private theorem chain_six_feasible : ChainsSerialBatchingCompletionTimeFeasible (chain 6) :=
  ⟨fun _ => 0, by unfold Prec; decide, by decide⟩

/-- Each job completes at `2` or later, and the one in the later batch at `3` or later, so the
total is at least `5`. -/
private theorem chain_four_infeasible : ¬ ChainsSerialBatchingCompletionTimeFeasible (chain 4) := by
  rintro ⟨β, -, hsum⟩
  change ∑ j : Fin 2, completionTime (chain 4) β j ≤ 4 at hsum
  rw [Fin.sum_univ_two] at hsum
  have a := le_completionTime 4 β 0
  have b := le_completionTime 4 β 1
  rcases le_total (β 0) (β 1) with h | h
  · have := two_le_sum 4 β 1 fun j' => by fin_cases j' <;> simp [h]
    omega
  · have := two_le_sum 4 β 0 fun j' => by fin_cases j' <;> simp [h]
    omega

/-- The precedence forbids putting job `1` in an earlier batch than job `0`. -/
example : ¬ ∀ j j', Prec (chain 9) j j' → ![1, 0] j ≤ ![1, 0] j' := by
  unfold Prec; decide

/-- The decision problem accepts the encoding of `chain 6`. -/
example : chainsSerialBatchingCompletionTimeDec (bitEncode (chain 6)) = true := by
  simp [chainsSerialBatchingCompletionTimeDec, bitDecode_bitEncode,
    chain_wellFormed 6 (by decide), chain_six_feasible]

/-- It rejects the encoding of the well-formed instance `chain 4`. -/
example : WellFormed (chain 4) ∧
    chainsSerialBatchingCompletionTimeDec (bitEncode (chain 4)) = false :=
  ⟨chain_wellFormed 4 (by decide), by
    simp [chainsSerialBatchingCompletionTimeDec, bitDecode_bitEncode, chain_four_infeasible]⟩

/-- Malformed but feasible: the pair `0 → 0` is not a strict order, yet every batching meets
it; the decision problem rejects the instance only through `WellFormed`. -/
example : ChainsSerialBatchingCompletionTimeFeasible ([1], [(0, 0)], 1, 2) ∧
    chainsSerialBatchingCompletionTimeDec
      (bitEncode (([1], [(0, 0)], 1, 2) : ChainsSerialBatchingCompletionTimeInstance)) =
        false := by
  have hw : ¬ WellFormed (([1], [(0, 0)], 1, 2) : ChainsSerialBatchingCompletionTimeInstance) :=
    fun h => h.2.1.irrefl ⟨0, by decide⟩ (by unfold Prec; decide)
  refine ⟨⟨fun _ => 0, by unfold Prec; decide, by decide⟩, ?_⟩
  simp [chainsSerialBatchingCompletionTimeDec, bitDecode_bitEncode, hw]

/-- Malformed: a pair naming a missing job, or a job with two immediate successors. -/
example : ¬ WellFormed (([1], [(0, 1)], 1, 2) : ChainsSerialBatchingCompletionTimeInstance) ∧
    ¬ WellFormed (([1, 1, 1], [(0, 1), (0, 2)], 1, 9) :
      ChainsSerialBatchingCompletionTimeInstance) := by
  refine ⟨fun h => absurd (h.1 (0, 1) (by decide)).2 (by decide), fun h => ?_⟩
  have := h.2.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (by unfold ImmediatePredecessor Prec; decide) (by unfold ImmediatePredecessor Prec; decide)
  exact absurd this (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsSerialBatchingCompletionTimeDec [true] = false := by
  have h : bitDecode (α := ChainsSerialBatchingCompletionTimeInstance) [true] = none := rfl
  simp [chainsSerialBatchingCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime
