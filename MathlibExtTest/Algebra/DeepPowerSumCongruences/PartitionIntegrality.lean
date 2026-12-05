/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DeepPowerSumCongruences.PartitionIntegrality
import MathlibExt.Algebra.DeepPowerSumCongruences.PowerSumExp

/-! # Tests for the integrality of partition class sums -/

open MetaMathlibExt

private def ones : Nat.Partition 2 := ⟨{1, 1}, by decide, by decide⟩

private theorem parts_two (s : Multiset ℕ) (hs : s.sum = 2) (hp : ∀ a ∈ s, 0 < a) :
    s = {2} ∨ s = {1, 1} := by
  cases s using Multiset.induction with
  | empty => simp at hs
  | cons a s =>
    have ha := hp a (by simp)
    simp only [Multiset.sum_cons] at hs
    have ht : ∀ i ∈ s, 0 < i := fun i hi => hp i (by simp [hi])
    by_cases h : s = 0
    · subst s; simp at hs; simp [hs]
    · have hn : 0 < s.sum := by
        obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h
        exact (ht b hb).trans_le (Multiset.le_sum_of_mem hb)
      have h1 : a = 1 := by omega
      have h2 : s.sum = 1 := by omega
      have hr := Multiset.eq_replicate_of_mem (s := s) (a := 1) (by
        intro b hb; have := ht b hb; have := Multiset.le_sum_of_mem hb; omega)
      rw [hr, Multiset.sum_replicate, smul_eq_mul, mul_one] at h2
      rw [hr, h2, h1]; simp

-- Both signed summands for the class of (2) have denominator two. Their sum is e₂,
-- so the mixed coefficient survives and the pure-square coefficient cancels.
private theorem class_two (σ : Type*) [Fintype σ] :
    pEquivClassSum σ 2 ({2} : Multiset ℕ) = MvPolynomial.esymm σ ℚ 2 := by
  have H : pEquivClass 2 ({2} : Multiset ℕ) = Finset.univ := by
    ext q
    simp only [pEquivClass, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases parts_two q.parts (by simpa using q.parts_sum) (fun _ => q.parts_pos) with h | h
    · rw [h]; exact .refl _
    · rw [h]; exact .rel _ _ (isPSplitting_replicate_singleton 2 le_rfl)
  rw [pEquivClassSum, H, esymm_eq_sum_partitions]
  rfl

private theorem class_two_bool : pEquivClassSum Bool 2 ({2} : Multiset ℕ) =
    MvPolynomial.monomial (Finsupp.single false 1 + Finsupp.single true 1) 1 := by
  rw [class_two, MvPolynomial.esymm_eq_sum_monomial]
  have h : (Finset.univ : Finset Bool).powersetCard 2 = {Finset.univ} := by decide
  rw [h, Finset.sum_singleton, Fintype.sum_bool, add_comm]

example : (pEquivClassSum Bool 2 ({2} : Multiset ℕ)).coeff
    (Finsupp.single false 1 + Finsupp.single true 1) = 1 := by
  simp [class_two_bool]

example : (pEquivClassSum Bool 2 ({2} : Multiset ℕ)).coeff (Finsupp.single false 2) = 0 := by
  rw [class_two_bool, MvPolynomial.coeff_monomial]
  apply ite_eq_right
  intro h
  have := DFunLike.congr_fun h true
  simp at this

-- The theorem also applies to a split representative and a monomial outside its degree.
example : ¬ 2 ∣ ((pEquivClassSum Bool 2 ones.parts).coeff (Finsupp.single true 5)).den :=
  pEquivClassSum_coeff_den_not_dvd Bool (p := 2) ones _
