/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion.Membership
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `PMPM2||Σw_iC_i` NP membership tests

Exercises the proved theorem `multipurposeParallelTwoMachinesWeightedCompletion_mem_NP` and the
verifier it produces on positive instances (including zero-length jobs, empty job lists, and
noncanonical natural-number payloads), negative instances, malformed instances, and truncated
encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

private abbrev clash (m K : ℕ) : MultipurposeParallelTwoMachinesWeightedCompletionInstance :=
  ((m, [[(1, [1])], [(1, [1])]], K), [1, 1])

private theorem clash_three_yes :
    multipurposeParallelTwoMachinesWeightedCompletionDec (bitEncode (clash 2 3)) = true := by
  classical
  have hw : WellFormed (clash 2 3) := by
    unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide
  have hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible (clash 2 3) :=
    ⟨fun _ => 1, fun t => t.1, by unfold IsMPMJobShopSchedule eligible opLength; decide,
      by unfold weight opLength; decide⟩
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

private theorem clash_two_no :
    multipurposeParallelTwoMachinesWeightedCompletionDec (bitEncode (clash 2 2)) = false := by
  classical
  have hnf : ¬ MultipurposeParallelTwoMachinesWeightedCompletionFeasible (clash 2 2) := by
    rintro ⟨a, σ, h, hK⟩
    let t0 : Operation (clash 2 2).1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let t1 : Operation (clash 2 2).1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    have ha0 : a t0 = 1 := by simpa [eligible, t0] using h.1 t0
    have ha1 : a t1 = 1 := by simpa [eligible, t1] using h.1 t1
    have hsep := h.2.1 t0 t1 (by decide) (ha0.trans ha1.symm) (by decide) (by decide)
    have hsum := Finset.sum_le_sum_of_subset
      (f := fun t : Operation (clash 2 2).1 => weight (clash 2 2) t.1 * (σ t + opLength _ t))
      (Finset.subset_univ ({t0, t1} : Finset (Operation (clash 2 2).1)))
    rw [Finset.sum_pair (by decide)] at hsum
    change 1 * (σ t0 + 1) + 1 * (σ t1 + 1) ≤ _ at hsum
    change σ t0 + 1 ≤ σ t1 ∨ σ t1 + 1 ≤ σ t0 at hsep
    change _ ≤ 2 at hK
    omega
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, hnf]

private theorem empty_jobs_zero_bound_yes :
    multipurposeParallelTwoMachinesWeightedCompletionDec
      (bitEncode (((2, [], 0), []) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance)) = true := by
  classical
  have hw : WellFormed (((2, [], 0), []) :
      MultipurposeParallelTwoMachinesWeightedCompletionInstance) := by
    unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide
  have hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible
      (((2, [], 0), []) : MultipurposeParallelTwoMachinesWeightedCompletionInstance) :=
    ⟨fun t => Fin.elim0 t.1, fun t => Fin.elim0 t.1,
      ⟨fun t => Fin.elim0 t.1, fun t => Fin.elim0 t.1, fun j => Fin.elim0 j⟩,
      by decide⟩
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

private theorem zero_length_job_yes :
    multipurposeParallelTwoMachinesWeightedCompletionDec
      (bitEncode (((2, [[(0, [1])], [(2, [1, 2])]], 4), [10, 2]) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance)) = true := by
  classical
  have hw : WellFormed (((2, [[(0, [1])], [(2, [1, 2])]], 4), [10, 2]) :
      MultipurposeParallelTwoMachinesWeightedCompletionInstance) := by
    unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide
  have hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible
      (((2, [[(0, [1])], [(2, [1, 2])]], 4), [10, 2]) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance) :=
    ⟨fun _ => 1, fun _ => 0, by unfold IsMPMJobShopSchedule eligible opLength; decide,
      by unfold weight opLength; decide⟩
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

private theorem decode_pair_delimit {α β : Type}
    [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]
    (p r : List Bool) :
    bitDecode (α := α × β) (delimit p ++ r) =
      match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p', r') => match bitDecode (α := α) p', bitDecode (α := β) r' with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]

/-- A noncanonical binary payload `[false]` for `m = 2` decodes to the same feasible instance. -/
private theorem noncanonical_m_yes :
    let noncanon : List Bool :=
      delimit (delimit [false] ++
        bitEncode (([[(1, [1])], [(1, [2])]], 2) : List (List (ℕ × List ℕ)) × ℕ)) ++
        bitEncode ([1, 1] : List ℕ)
    multipurposeParallelTwoMachinesWeightedCompletionDec noncanon = true := by
  classical
  intro noncanon
  have h1 : bitDecode (α := MPMJobShopInstance)
      (delimit [false] ++
        bitEncode (([[(1, [1])], [(1, [2])]], 2) : List (List (ℕ × List ℕ)) × ℕ)) =
      some (2, [[(1, [1])], [(1, [2])]], 2) := by
    rw [decode_pair_delimit, bitDecode_bitEncode]
    have h2 : bitDecode (α := ℕ) [false] = some 2 := rfl
    rw [h2]
  have hd : bitDecode (α := MultipurposeParallelTwoMachinesWeightedCompletionInstance) noncanon =
      some ((2, [[(1, [1])], [(1, [2])]], 2), [1, 1]) := by
    dsimp only [noncanon]
    rw [decode_pair_delimit, h1, bitDecode_bitEncode]
  have hw : WellFormed (((2, [[(1, [1])], [(1, [2])]], 2), [1, 1]) :
      MultipurposeParallelTwoMachinesWeightedCompletionInstance) := by
    unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide
  have hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible
      (((2, [[(1, [1])], [(1, [2])]], 2), [1, 1]) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance) :=
    ⟨fun t => t.1 + 1, fun _ => 0, by unfold IsMPMJobShopSchedule eligible opLength; decide,
      by unfold weight opLength; decide⟩
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, hd, hw, hf]

/-- Extract the polynomial-time verifier from
`multipurposeParallelTwoMachinesWeightedCompletion_mem_NP` and exercise it on yes-instances
(including empty, zero-length, and noncanonical inputs), a no-instance, a malformed instance
(`m = 3`), and a truncated encoding. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (clash 2 3)).length ∧
      R (bitEncode (clash 2 3), w) = true) ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode (((2, [], 0), []) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance)).length ∧
      R (bitEncode (((2, [], 0), []) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance), w) = true) ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode (((2, [[(0, [1])], [(2, [1, 2])]], 4), [10, 2]) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance)).length ∧
      R (bitEncode (((2, [[(0, [1])], [(2, [1, 2])]], 4), [10, 2]) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance), w) = true) ∧
    (∃ w : List Bool,
      let noncanon : List Bool :=
        delimit (delimit [false] ++
          bitEncode (([[(1, [1])], [(1, [2])]], 2) : List (List (ℕ × List ℕ)) × ℕ)) ++
          bitEncode ([1, 1] : List ℕ)
      w.length ≤ p.eval noncanon.length ∧ R (noncanon, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (clash 2 2)).length →
      R (bitEncode (clash 2 2), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (clash 3 3)).length →
      R (bitEncode (clash 3 3), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, hiff⟩ := multipurposeParallelTwoMachinesWeightedCompletion_mem_NP
  refine ⟨p, R, hR,
    (hiff _).mp clash_three_yes,
    (hiff _).mp empty_jobs_zero_bound_yes,
    (hiff _).mp zero_length_job_yes,
    (hiff _).mp noncanonical_m_yes,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode (clash 2 2), w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      rw [clash_two_no] at ha
      contradiction
  · cases hr : R (bitEncode (clash 3 3), w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      have hbad : multipurposeParallelTwoMachinesWeightedCompletionDec (bitEncode (clash 3 3)) =
          false := by
        classical
        have hnw : ¬ WellFormed (clash 3 3) := by
          unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed
          decide
        simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, hnw]
      rw [hbad] at ha
      contradiction
  · cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      have hbad : multipurposeParallelTwoMachinesWeightedCompletionDec [true] = false := by
        have hd :
            bitDecode (α := MultipurposeParallelTwoMachinesWeightedCompletionInstance) [true] =
              none := rfl
        simp [multipurposeParallelTwoMachinesWeightedCompletionDec, hd]
      rw [hbad] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
