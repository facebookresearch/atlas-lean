/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClassConstrainedKnapsackDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ClassConstrainedKnapsack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ClassConstrainedKnapsackInstance) :
    classConstrainedKnapsackDec (bitEncode i) = true ↔
      WellFormed i ∧ ClassConstrainedKnapsackFeasible i := by
  simp [classConstrainedKnapsackDec, bitDecode_bitEncode]

/-- One knapsack of capacity `2` takes both units of the one class. -/
private theorem one_feasible :
    ClassConstrainedKnapsackFeasible (([2], [(2, 1)], 2) : ClassConstrainedKnapsackInstance) :=
  ⟨fun _ _ => true, fun _ _ => 2, by decide, by decide, by decide, by decide, by decide⟩

/-- The decision problem accepts one knapsack of capacity `2` with target `2`. -/
example : classConstrainedKnapsackDec
    (bitEncode (([2], [(2, 1)], 2) : ClassConstrainedKnapsackInstance)) = true := by
  have hw : WellFormed (([2], [(2, 1)], 2) : ClassConstrainedKnapsackInstance) := by
    unfold WellFormed; decide
  simp [classConstrainedKnapsackDec, bitDecode_bitEncode, hw, one_feasible]

/-- The arithmetic behind the no-instance: a class allowed in one knapsack of capacity `1`
places at most one unit. -/
private theorem split_key (I : Fin 2 → Fin 1 → Bool) (Q : Fin 2 → Fin 1 → ℕ)
    (hcnt : ∑ k, (I k 0).toNat ≤ 1) (h0 : ∑ j, Q 0 j ≤ 1) (h1 : ∑ j, Q 1 j ≤ 1)
    (hz : ∀ k j, I k j = false → Q k j = 0) (hK : 2 ≤ ∑ k, ∑ j, Q k j) : False := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_one] at hcnt h0 h1 hK
  have i0 : I 0 0 = true := by
    by_contra h
    have := hz 0 0 (by simpa using h)
    omega
  have i1 : I 1 0 = true := by
    by_contra h
    have := hz 1 0 (by simpa using h)
    omega
  rw [i0, i1] at hcnt
  simp at hcnt

/-- Two knapsacks of capacity `1` cannot both hold a class allowed in only one of them. -/
private theorem split_infeasible :
    ¬ ClassConstrainedKnapsackFeasible (([1, 1], [(2, 1)], 2) :
      ClassConstrainedKnapsackInstance) := by
  rintro ⟨I, Q, -, hcnt, hcap, hz, hK⟩
  exact split_key I Q (hcnt ⟨0, by decide⟩) (hcap ⟨0, by decide⟩) (hcap ⟨1, by decide⟩) hz hK

/-- The decision problem rejects the well-formed split class. -/
example : WellFormed (([1, 1], [(2, 1)], 2) : ClassConstrainedKnapsackInstance) ∧
    classConstrainedKnapsackDec
      (bitEncode (([1, 1], [(2, 1)], 2) : ClassConstrainedKnapsackInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [classConstrainedKnapsackDec, bitDecode_bitEncode, split_infeasible]

/-- Spare capacity breaks the balance of capacities and amounts but not feasibility. -/
private theorem spare_feasible :
    ClassConstrainedKnapsackFeasible (([3], [(2, 1)], 2) : ClassConstrainedKnapsackInstance) :=
  ⟨fun _ _ => true, fun _ _ => 2, by decide, by decide, by decide, by decide, by decide⟩

/-- Well-formedness requires the capacities to sum to the amounts, so the decision problem
rejects the spare capacity. -/
example : ¬ WellFormed (([3], [(2, 1)], 2) : ClassConstrainedKnapsackInstance) ∧
    classConstrainedKnapsackDec
      (bitEncode (([3], [(2, 1)], 2) : ClassConstrainedKnapsackInstance)) = false := by
  have hw : ¬ WellFormed (([3], [(2, 1)], 2) : ClassConstrainedKnapsackInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [classConstrainedKnapsackDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the target `0`. -/
example : ¬ WellFormed (([2], [(2, 1)], 0) : ClassConstrainedKnapsackInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : classConstrainedKnapsackDec [true] = false := by
  have h : bitDecode (α := ClassConstrainedKnapsackInstance) [true] = none := rfl
  simp [classConstrainedKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.ClassConstrainedKnapsack
