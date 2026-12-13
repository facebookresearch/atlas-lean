/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Push

/-!
# Tests for Erdős Problem 56

The refutation yields an admissible set of maximum cardinality which strictly exceeds the
first-prime multiples. The concrete set `{6, 10, 15}` has no two pairwise coprime elements,
although the greatest common divisor of all three elements is one.
-/

namespace MathlibExtTest.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56

open MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56Wanted

example : ∃ k N : ℕ, 1 ≤ k ∧ Nat.nth Nat.Prime (k - 1) ≤ N ∧
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ NoPairwiseCoprimeSubset k A ∧
      (firstPrimesMultiples N k).card < A.card ∧
      ∀ B ⊆ Finset.Icc 1 N, NoPairwiseCoprimeSubset k B → B.card ≤ A.card := by
  classical
  have h := firstPrimesMultiplesLargest_refuted
  unfold firstPrimesMultiplesLargest at h
  push Not at h
  obtain ⟨k, N, hk, hN, A, hA, hfree, hcard⟩ := h
  let candidates := (Finset.Icc 1 N).powerset.filter (NoPairwiseCoprimeSubset k)
  have hmem : A ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hfree⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨A, hmem⟩
  obtain ⟨hMI, hMfree⟩ := Finset.mem_filter.mp hM
  refine ⟨k, N, hk, hN, M, Finset.mem_powerset.mp hMI, hMfree,
    hcard.trans_le (hmax A hmem), ?_⟩
  intro B hB hBfree
  exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hBfree⟩)

example : NoPairwiseCoprimeSubset 1 {6, 10, 15} := by
  intro S hS hcard hpair
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hcop := hpair hx hy hne
  have hxA := hS hx
  have hyA := hS hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hyA
  rcases hxA with rfl | rfl | rfl <;> rcases hyA with rfl | rfl | rfl <;>
    norm_num [Nat.Coprime] at hcop

example : Nat.gcd 6 (Nat.gcd 10 15) = 1 := by decide

example : (firstPrimesMultiples 15 2).card = 10 := by
  classical
  have hmem : ∀ m, (∃ i < 2, Nat.nth Nat.Prime i ∣ m) ↔ 2 ∣ m ∨ 3 ∣ m := by
    intro m
    constructor
    · rintro ⟨i, hi, hd⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact Or.inl (by simpa [Nat.nth_prime_zero_eq_two] using hd)
      · exact Or.inr (by simpa [Nat.nth_prime_one_eq_three] using hd)
    · rintro (hd | hd)
      · exact ⟨0, by omega, by simpa [Nat.nth_prime_zero_eq_two] using hd⟩
      · exact ⟨1, by omega, by simpa [Nat.nth_prime_one_eq_three] using hd⟩
  simp only [firstPrimesMultiples, hmem]
  decide

end MathlibExtTest.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56
