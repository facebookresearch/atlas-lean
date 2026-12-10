/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms

/-!
# Tests for Lee's two forms of double-perfect partitions

The examples force each form with a nonempty tail and check the lower bound.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109, Corollary 1 with displays (5), (6).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms

open MetaMathlibExt

private theorem double_perfect_thirteen : IsDoublePerfectOfOrder 1 13 {1, 1, 1, 2, 2, 6} := by
  apply (isDoublePerfect_one_iff 13 (by decide) _).mpr
  refine ⟨{1, 2, 2, 6}, ?_, Or.inl ⟨by decide, by decide⟩⟩
  unfold IsPerfectPartition subpartitionCount
  decide

private theorem double_perfect_seven : IsDoublePerfectOfOrder 1 7 {1, 1, 2, 3} := by
  apply (isDoublePerfect_one_iff 7 (by decide) _).mpr
  refine ⟨{1, 1, 3}, ?_, Or.inr ⟨by decide, by decide⟩⟩
  unfold IsPerfectPartition subpartitionCount
  decide

example : ∃ q₂ : ℕ, ∃ qs : List ℕ, 1 < q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧ qs ≠ [] ∧
    ({1, 1, 1, 2, 2, 6} : Multiset ℕ) =
      Multiset.replicate 3 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((2 * (q₂ + 1)) * ·) := by
  obtain ⟨q₂, qs, hq₂, hqs, heq⟩ | ⟨q₁, qs, hq₁, -, heq⟩ :=
    doublePerfect_lee_forms 13 (by decide) _ double_perfect_thirteen
  · refine ⟨q₂, qs, hq₂, hqs, ?_, heq⟩
    intro hnil
    have hcount := congrArg (Multiset.count 6) heq
    simp [hnil, perfectPartitionOfFactorization, Multiset.count_replicate] at hcount
  · have hnone : 2 ∉ (perfectPartitionOfFactorization (qs.map (· + 1))).map
        ((q₁ + 1) * ·) := by
      rintro hmem
      obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp hmem
      have hle := Nat.le_of_dvd (by decide : 0 < 2) (Dvd.intro a ha)
      omega
    have hcount := congrArg (Multiset.count 2) heq
    simp [Multiset.count_replicate, Multiset.count_eq_zero_of_notMem hnone] at hcount

example : ∃ q₁ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ (∀ q ∈ qs, 1 ≤ q) ∧ qs ≠ [] ∧
    ({1, 1, 2, 3} : Multiset ℕ) = Multiset.replicate q₁ 1 + {2} +
      (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 1) * ·) := by
  obtain ⟨q₂, qs, -, -, heq⟩ | ⟨q₁, qs, hq₁, hqs, heq⟩ :=
    doublePerfect_lee_forms 7 (by decide) _ double_perfect_seven
  · have hcount := congrArg (Multiset.count 1) heq
    simp [Multiset.count_replicate] at hcount
  · refine ⟨q₁, qs, hq₁, hqs, ?_, heq⟩
    intro hnil
    have hcount := congrArg (Multiset.count 3) heq
    simp [hnil, perfectPartitionOfFactorization, Multiset.count_replicate] at hcount

example : ∃ q₁ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
    ({1, 1, 2} : Multiset ℕ) = Multiset.replicate q₁ 1 + {2} +
      (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 1) * ·) := by
  have hl : IsDoublePerfectOfOrder 1 4 {1, 1, 2} := by
    unfold IsDoublePerfectOfOrder subpartitionCount
    decide
  obtain ⟨q₂, qs, -, -, heq⟩ | h := doublePerfect_lee_forms 4 (by decide) _ hl
  · have hcount := congrArg (Multiset.count 1) heq
    simp [Multiset.count_replicate] at hcount
  · exact h

example : IsDoublePerfectOfOrder 1 3 {1, 1, 1} ∧
    ¬ ((∃ q₂ : ℕ, ∃ qs : List ℕ, 1 < q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
        ({1, 1, 1} : Multiset ℕ) = Multiset.replicate 3 1 + Multiset.replicate q₂ 2 +
          (perfectPartitionOfFactorization (qs.map (· + 1))).map ((2 * (q₂ + 1)) * ·)) ∨
      (∃ q₁ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
        ({1, 1, 1} : Multiset ℕ) = Multiset.replicate q₁ 1 + {2} +
          (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 1) * ·))) := by
  constructor
  · unfold IsDoublePerfectOfOrder subpartitionCount
    decide
  · rintro (⟨q₂, qs, hq₂, -, heq⟩ | ⟨q₁, qs, -, -, heq⟩)
    · have hcount := congrArg (Multiset.count 2) heq
      simp at hcount
      omega
    · have hcount := congrArg (Multiset.count 2) heq
      simp [Multiset.count_replicate] at hcount
      omega

end MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms
