/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordEventuallyContains
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for late Tribonacci successor records

At a real root between `9 / 5` and `19 / 10`, the second positive and negative error
indices are respectively `3` and `5`. For any choice of Tribonacci representations,
the theorem therefore supplies a common threshold beyond which positive records use
`T₃` and negative records use `T₅`.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 4, part 3 (`jis-2025-25.5.4-prop-4`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace TribonacciWythoffTribonacciSuccRecordEventuallyContains

open MetaMathlibExt

open scoped Classical in
private theorem second_positive (α : ℝ) (hl : 9 / 5 ≤ α) (hu : α ≤ 19 / 10) :
    Nat.nth (fun i => 0 < (tribonacci (i + 1) : ℝ) - α * tribonacci i) 1 = 3 := by
  let p (i : ℕ) := 0 < (tribonacci (i + 1) : ℝ) - α * tribonacci i
  have h0 : ¬ p 0 := by norm_num [p, tribonacci]
  have h1 : p 1 := by norm_num [p, tribonacci]
  have h2 : ¬ p 2 := by norm_num [p, tribonacci]; linarith
  have h3 : p 3 := by norm_num [p, tribonacci]; linarith
  have hc : Nat.count p 3 = 1 := by
    norm_num [Nat.count_succ, Nat.count_zero, h0, h1, h2]
  have h := Nat.nth_count h3
  rw [hc] at h
  exact h

open scoped Classical in
private theorem second_negative (α : ℝ) (hl : 9 / 5 ≤ α) (hu : α ≤ 19 / 10) :
    Nat.nth (fun i => (tribonacci (i + 1) : ℝ) - α * tribonacci i < 0) 1 = 5 := by
  let p (i : ℕ) := (tribonacci (i + 1) : ℝ) - α * tribonacci i < 0
  have h0 : ¬ p 0 := by norm_num [p, tribonacci]
  have h1 : ¬ p 1 := by norm_num [p, tribonacci]
  have h2 : p 2 := by norm_num [p, tribonacci]; linarith
  have h3 : ¬ p 3 := by norm_num [p, tribonacci]; linarith
  have h4 : ¬ p 4 := by norm_num [p, tribonacci]; linarith
  have h5 : p 5 := by norm_num [p, tribonacci]; linarith
  have hc : Nat.count p 5 = 1 := by
    norm_num [Nat.count_succ, Nat.count_zero, h0, h1, h2, h3, h4]
  have h := Nat.nth_count h5
  rw [hc] at h
  exact h

private theorem late_both (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (hl : 9 / 5 ≤ α) (hu : α ≤ 19 / 10)
    (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) :
    ∃ N₀, ∀ N > N₀,
      (R (Nat.nth (fun n => 0 < n ∧ ∀ m < n,
        (tribonacciValue (0 :: R m) : ℝ) - α * m <
          tribonacciValue (0 :: R n) - α * n) N)).getD 0 0 = 1 ∧
      (R (Nat.nth (fun n => 0 < n ∧ ∀ m < n,
        (tribonacciValue (0 :: R n) : ℝ) - α * n <
          tribonacciValue (0 :: R m) - α * m) N)).getD 2 0 = 1 := by
  have h := tribonacciSucc_record_eventually_contains α hα R hR 2 (by decide)
  simp only [Nat.reduceSub, second_positive α hl hu, second_negative α hl hu] at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  refine ⟨max a b, fun N hN => ⟨ha N ?_, hb N ?_⟩⟩ <;> omega

example (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) :
    ∃ α : ℝ, α ^ 3 = α ^ 2 + α + 1 ∧ 9 / 5 ≤ α ∧ α ≤ 19 / 10 ∧
      ∃ N₀, ∀ N > N₀,
        (R (Nat.nth (fun n => 0 < n ∧ ∀ m < n,
          (tribonacciValue (0 :: R m) : ℝ) - α * m <
            tribonacciValue (0 :: R n) - α * n) N)).getD 0 0 = 1 ∧
        (R (Nat.nth (fun n => 0 < n ∧ ∀ m < n,
          (tribonacciValue (0 :: R n) : ℝ) - α * n <
            tribonacciValue (0 :: R m) - α * m) N)).getD 2 0 = 1 := by
  let f (x : ℝ) := x ^ 3 - (x ^ 2 + x + 1)
  have hc : Continuous f := by fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f (9 / 5)) (f (19 / 10)) := by
    constructor <;> norm_num [f]
  obtain ⟨α, hα, hroot⟩ := intermediate_value_Icc (a := (9 / 5 : ℝ)) (b := 19 / 10)
    (by norm_num) hc.continuousOn hz
  have heq : α ^ 3 = α ^ 2 + α + 1 := sub_eq_zero.mp hroot
  exact ⟨α, heq, hα.1, hα.2, late_both α heq hα.1 hα.2 R hR⟩

end TribonacciWythoffTribonacciSuccRecordEventuallyContains
end MathlibExtTest.Combinatorics.Enumerative
