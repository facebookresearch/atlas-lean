/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordOfPartialSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

/-!
# Tests for partial sums of Tribonacci successor records

For any choice of canonical representations, the two-summand positive and negative partial
sums give records at 3 and 28. An exact cubic root in a rational interval witnesses both
conclusions.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 4, part 2 and its negative analogue (`jis-2025-25.5.4-prop-4`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordOfPartialSum

open MetaMathlibExt

private theorem first_indices (α : ℝ) (hl : 919 / 500 ≤ α) (hu : α ≤ 46 / 25) :
    Nat.nth (fun i => 0 < (tribonacci (i + 1) : ℝ) - α * tribonacci i) 1 = 3 ∧
    Nat.nth (fun i => 0 < (tribonacci (i + 1) : ℝ) - α * tribonacci i) 2 = 4 ∧
    Nat.nth (fun i => (tribonacci (i + 1) : ℝ) - α * tribonacci i < 0) 1 = 5 ∧
    Nat.nth (fun i => (tribonacci (i + 1) : ℝ) - α * tribonacci i < 0) 2 = 8 := by
  classical
  let p (i : ℕ) := 0 < (tribonacci (i + 1) : ℝ) - α * tribonacci i
  let q (i : ℕ) := (tribonacci (i + 1) : ℝ) - α * tribonacci i < 0
  have hp (i : ℕ) (hi : i ≤ 8) : p i ↔ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 := by
    interval_cases i <;> norm_num [p, tribonacci] <;> linarith
  have hq (i : ℕ) (hi : i ≤ 8) : q i ↔ i = 2 ∨ i = 5 ∨ i = 8 := by
    interval_cases i <;> norm_num [q, tribonacci] <;> linarith
  have cp (t : ℕ) (ht : t ≤ 8) : Nat.count p t =
      Nat.count (fun i => i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7) t := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    exact hp i (by have hh := Finset.mem_range.mp hi; omega)
  have cq (t : ℕ) (ht : t ≤ 8) : Nat.count q t =
      Nat.count (fun i => i = 2 ∨ i = 5 ∨ i = 8) t := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    exact hq i (by have hh := Finset.mem_range.mp hi; omega)
  have cp3 : Nat.count p 3 = 1 := by rw [cp 3 (by decide)]; decide
  have cp4 : Nat.count p 4 = 2 := by rw [cp 4 (by decide)]; decide
  have cq5 : Nat.count q 5 = 1 := by rw [cq 5 (by decide)]; decide
  have cq8 : Nat.count q 8 = 2 := by rw [cq 8 (by decide)]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [cp3] using Nat.nth_count ((hp 3 (by decide)).2 (by decide))
  · simpa only [cp4] using Nat.nth_count ((hp 4 (by decide)).2 (by decide))
  · simpa only [cq5] using Nat.nth_count ((hq 5 (by decide)).2 (by decide))
  · simpa only [cq8] using Nat.nth_count ((hq 8 (by decide)).2 (by decide))

private theorem concrete_records (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (hl : 919 / 500 ≤ α) (hu : α ≤ 46 / 25) (R : ℕ → List ℕ)
    (hR : ∀ n, IsTribonacciRepr (R n) n) :
    (∀ m < 3, (tribonacciValue (0 :: R m) : ℝ) - α * m < 6 - α * 3) ∧
    (∀ m < 28, 51 - α * 28 < (tribonacciValue (0 :: R m) : ℝ) - α * m) := by
  obtain ⟨hp1, hp2, hq1, hq2⟩ := first_indices α hl hu
  have h := tribonacciSucc_record_of_partial_sum α hα R hR 2 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
    hp1, hp2, hq1, hq2, zero_add] at h
  have h3 : tribonacci 3 + tribonacci 4 = 3 := by decide
  have h28 : tribonacci 5 + tribonacci 8 = 28 := by decide
  rw [h3, h28] at h
  have hs3 := tribonacciValue_cons_zero_of_noncanonical [1, 1] (R 3) 3
    (by simp) (by decide) (hR 3)
  have hs28 := tribonacciValue_cons_zero_of_noncanonical [0, 0, 1, 0, 0, 1] (R 28) 28
    (by simp) (by decide) (hR 28)
  have hv3 : tribonacciValue (0 :: R 3) = 6 := hs3.symm.trans (by decide)
  have hv28 : tribonacciValue (0 :: R 28) = 51 := hs28.symm.trans (by decide)
  simpa only [hv3, hv28, Nat.cast_ofNat] using And.intro h.1.2 h.2.2

example (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) :
    ∃ α : ℝ, α ^ 3 = α ^ 2 + α + 1 ∧
      (∀ m < 3, (tribonacciValue (0 :: R m) : ℝ) - α * m < 6 - α * 3) ∧
      (∀ m < 28, 51 - α * 28 < (tribonacciValue (0 :: R m) : ℝ) - α * m) := by
  let f (x : ℝ) := x ^ 3 - (x ^ 2 + x + 1)
  have hc : Continuous f :=
    (continuous_id.pow 3).sub ((continuous_id.pow 2).add continuous_id |>.add continuous_const)
  have hzmem : (0 : ℝ) ∈ Set.Icc (f (919 / 500)) (f (46 / 25)) := by
    constructor <;> norm_num [f]
  obtain ⟨α, hα, hz⟩ := intermediate_value_Icc (a := (919 / 500 : ℝ)) (b := 46 / 25)
    (by norm_num) hc.continuousOn hzmem
  have hroot : α ^ 3 = α ^ 2 + α + 1 := sub_eq_zero.mp hz
  exact ⟨α, hroot, concrete_records α hroot hα.1 hα.2 R hR⟩

end MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordOfPartialSum
