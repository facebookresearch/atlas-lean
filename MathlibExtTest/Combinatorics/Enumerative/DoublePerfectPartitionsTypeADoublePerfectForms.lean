/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms

/-! # Tests for `DoublePerfectPartitionsTypeADoublePerfectForms` -/

namespace MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms

open MetaMathlibExt

-- Parts of the form `b * x` with `b ≥ 2` are never `1`.
private theorem map_count_one_eq_zero (b : ℕ) (hb : 2 ≤ b) (m : Multiset ℕ) :
    (m.map (b * ·)).count 1 = 0 := by
  apply Multiset.count_eq_zero_of_notMem
  intro hmem
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hmem
  rcases x with _ | x
  · simp at hx
  · have hle : 2 ≤ b * (x + 1) := by
      rw [mul_add, mul_one]
      exact le_add_left hb
    omega

-- The ones shape at a non-degenerate total: the perfect core is `(1, 2, 2)`.
private theorem htypeA1 : IsTypeADoublePerfect 1 7 {1, 1, 1, 2, 2} := by
  apply (isTypeADoublePerfect_iff 1 7 (by decide) (by decide) _).mpr
  refine ⟨{1, 2, 2}, by unfold IsPerfectPartition subpartitionCount; decide,
    Or.inl ⟨by decide, by decide⟩⟩

-- The ones shape occurs: `7 - 1 = 2 * 3` with core `P(2, 3)`.
example : ∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ 2 * as.prod = 7 - 1 ∧
    ({1, 1, 1, 2, 2} : Multiset ℕ) =
      Multiset.replicate 2 1 + perfectPartitionOfFactorization (2 :: as) := by
  have h := typeADoublePerfect_forms 1 7 (by decide) (by decide) _ htypeA1
  rcases h with h | h
  · exact h
  · exfalso
    obtain ⟨as, hall, hprod, -, heq⟩ := h
    have hcount : Multiset.count 1 (perfectPartitionOfFactorization as) = 3 := by
      have h := congrArg (Multiset.count 1) heq
      have hL : Multiset.count 1 ({1, 1, 1, 2, 2} : Multiset ℕ) = 3 := by decide
      have hR : Multiset.count 1 ({1 + 1} : Multiset ℕ) = 0 := by decide
      rw [hL, Multiset.count_add, hR, Nat.add_zero] at h
      omega
    cases as with
    | nil =>
      have h0 : Multiset.count 1 (perfectPartitionOfFactorization []) = 0 := by decide
      omega
    | cons b rest =>
      have hb2 : 2 ≤ b := hall b (by simp)
      simp only [perfectPartitionOfFactorization] at hcount
      rw [Multiset.count_add, Multiset.count_replicate_self,
        map_count_one_eq_zero b hb2] at hcount
      have hb4 : b = 4 := by omega
      subst hb4
      rw [List.prod_cons] at hprod
      omega

-- The singleton shape occurs: `7 - 1 = 6` with core `P(6)`.
example : ∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = 7 - 1 ∧
    as.head? ≠ some 2 ∧ ({1, 1, 1, 1, 1, 2} : Multiset ℕ) =
      perfectPartitionOfFactorization as + {2} := by
  have h := typeADoublePerfect_forms 1 7 (by decide) (by decide) _
    isTypeADoublePerfect_one_seven
  rcases h with h | h
  · exfalso
    obtain ⟨as, -, -, heq⟩ := h
    have hP :
        Multiset.count 1 (perfectPartitionOfFactorization ((1 + 1) :: as)) = 1 := by
      simp only [perfectPartitionOfFactorization]
      rw [Multiset.count_add, Multiset.count_replicate_self,
        map_count_one_eq_zero (1 + 1) (by decide)]
    have h := congrArg (Multiset.count 1) heq
    have hL : Multiset.count 1 ({1, 1, 1, 1, 1, 2} : Multiset ℕ) = 5 := by decide
    rw [hL, Multiset.count_add, Multiset.count_replicate_self, hP] at h
    omega
  · exact h

-- The ones shape at order two: the perfect core is `(1^2, 3)`.
private theorem htypeA2ones : IsTypeADoublePerfect 2 8 {1, 1, 1, 1, 1, 3} := by
  apply (isTypeADoublePerfect_iff 2 8 (by decide) (by decide) _).mpr
  refine ⟨{1, 1, 3}, by unfold IsPerfectPartition subpartitionCount; decide,
    Or.inl ⟨by decide, by decide⟩⟩

-- The ones shape occurs at order two: `8 - 2 = 3 * 2` with core `P(3, 2)`.
example : ∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ 3 * as.prod = 8 - 2 ∧
    ({1, 1, 1, 1, 1, 3} : Multiset ℕ) =
      Multiset.replicate 3 1 + perfectPartitionOfFactorization (3 :: as) := by
  have h := typeADoublePerfect_forms 2 8 (by decide) (by decide) _ htypeA2ones
  rcases h with h | h
  · exact h
  · exact ⟨[2], by decide, by decide, by decide⟩

-- The singleton shape at order two: the perfect core is `(1, 2^2)`.
private theorem htypeA2sing : IsTypeADoublePerfect 2 8 {1, 2, 2, 3} := by
  apply (isTypeADoublePerfect_iff 2 8 (by decide) (by decide) _).mpr
  refine ⟨{1, 2, 2}, by unfold IsPerfectPartition subpartitionCount; decide,
    Or.inr ⟨by decide, by decide, by decide⟩⟩

-- The singleton shape occurs at order two: `8 - 2 = 6` with core `P(2, 3)`.
example : ∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = 8 - 2 ∧
    as.head? ≠ some 3 ∧ ({1, 2, 2, 3} : Multiset ℕ) =
      perfectPartitionOfFactorization as + {3} := by
  have h := typeADoublePerfect_forms 2 8 (by decide) (by decide) _ htypeA2sing
  rcases h with h | h
  · exfalso
    obtain ⟨as, -, -, heq⟩ := h
    have hP :
        Multiset.count 1 (perfectPartitionOfFactorization ((2 + 1) :: as)) = 2 := by
      simp only [perfectPartitionOfFactorization]
      rw [Multiset.count_add, Multiset.count_replicate_self,
        map_count_one_eq_zero (2 + 1) (by decide)]
    have h := congrArg (Multiset.count 1) heq
    have hL : Multiset.count 1 ({1, 2, 2, 3} : Multiset ℕ) = 1 := by decide
    rw [hL, Multiset.count_add, Multiset.count_replicate_self, hP] at h
    omega
  · exact h

end MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms
