/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.TwoPartSizes
meta import Mathlib.Combinatorics.Enumerative.Partition.Basic
meta import Mathlib.NumberTheory.ArithmeticFunction.Misc

open scoped BigOperators

namespace Nat.Partition

private theorem not_sum_two_squares_of_check (n : ℕ)
    (h : ∀ a b : Fin (n.sqrt + 1), (a : ℕ) ^ 2 + (b : ℕ) ^ 2 ≠ n) :
    ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  rintro ⟨a, b, hab⟩
  have ha := Nat.le_sqrt'.mpr (show a ^ 2 ≤ n by omega)
  have hb := Nat.le_sqrt'.mpr (show b ^ 2 ≤ n by omega)
  exact h ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩ hab

-- Two distinct sizes allow repeated parts. For 3, only 2 + 1 qualifies.
private theorem count_two_sizes_zero :
    (Finset.univ.filter fun p : Partition 0 => p.parts.toFinset.card = 2).card = 0 := by decide +kernel

/-- info: (1, 6) -/
#guard_msgs in
#eval ((Finset.univ.filter fun p : Partition 3 => p.parts.toFinset.card = 2).card,
  (Finset.univ.filter fun p : Partition 6 => p.parts.toFinset.card = 2).card)

-- The canonical enumeration uses sorted composition boundaries. Evaluate it in the test runner
-- and use kernel reduction for the arithmetic contributions.
private theorem square_and_divisor_terms_six :
    (∑ k ∈ (Finset.Icc 1 (Nat.sqrt 6)).filter (fun k => k ^ 2 < 6),
        ArithmeticFunction.sigma 0 (6 - k ^ 2)) + ArithmeticFunction.sigma 1 6 / 2 = 10 := by
  decide +kernel

/-- info: 0 -/
#guard_msgs in
#eval ((Finset.univ.filter fun p : Partition 6 => p.parts.toFinset.card = 2).card +
  (∑ k ∈ (Finset.Icc 1 (Nat.sqrt 6)).filter (fun k => k ^ 2 < 6),
    ArithmeticFunction.sigma 0 (6 - k ^ 2)) + ArithmeticFunction.sigma 1 6 / 2) % 4

private theorem congruence_six :
    (Finset.univ.filter fun p : Partition 6 => p.parts.toFinset.card = 2).card +
      (∑ k ∈ (Finset.Icc 1 (Nat.sqrt 6)).filter (fun k => k ^ 2 < 6),
        ArithmeticFunction.sigma 0 (6 - k ^ 2)) +
      ArithmeticFunction.sigma 1 6 / 2 ≡ 0 [MOD 4] :=
  card_twoPartSizes_add_sigma_modEq_zero (m := 3) rfl (by decide)
    (not_sum_two_squares_of_check 6 (by decide +kernel))

-- These calls compute the hypotheses and instantiate the theorem at two more admissible values.
-- 30 also exercises an input outside the progression 16n + 6.
private theorem congruence_twenty_two :
    (Finset.univ.filter fun p : Partition 22 => p.parts.toFinset.card = 2).card +
      (∑ k ∈ (Finset.Icc 1 (Nat.sqrt 22)).filter (fun k => k ^ 2 < 22),
        ArithmeticFunction.sigma 0 (22 - k ^ 2)) +
      ArithmeticFunction.sigma 1 22 / 2 ≡ 0 [MOD 4] :=
  card_twoPartSizes_add_sigma_modEq_zero (m := 11) rfl (by decide)
    (not_sum_two_squares_of_check 22 (by decide +kernel))

private theorem congruence_thirty :
    (Finset.univ.filter fun p : Partition 30 => p.parts.toFinset.card = 2).card +
      (∑ k ∈ (Finset.Icc 1 (Nat.sqrt 30)).filter (fun k => k ^ 2 < 30),
        ArithmeticFunction.sigma 0 (30 - k ^ 2)) +
      ArithmeticFunction.sigma 1 30 / 2 ≡ 0 [MOD 4] :=
  card_twoPartSizes_add_sigma_modEq_zero (m := 15) rfl (by decide)
    (not_sum_two_squares_of_check 30 (by decide +kernel))

-- 2 has odd half and is the sum of two squares. Its residue is 2.
private theorem two_is_sum_two_squares : ∃ a b : ℕ, a ^ 2 + b ^ 2 = 2 := ⟨1, 1, rfl⟩

private theorem count_two_sizes_two :
    (Finset.univ.filter fun p : Partition 2 => p.parts.toFinset.card = 2).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hp).2
  have ha : a ∈ p.parts := Multiset.mem_toFinset.mp (by simp [hs])
  have hb : b ∈ p.parts := Multiset.mem_toFinset.mp (by simp [hs])
  have ha_pos := p.parts_pos ha
  have hb_pos := p.parts_pos hb
  have hca := Multiset.count_pos.mpr ha
  have hcb := Multiset.count_pos.mpr hb
  have hsum : p.parts.count a * a + p.parts.count b * b = 2 := by
    simpa only [hs, Finset.sum_pair hab, smul_eq_mul] using
      (Finset.sum_multiset_count p.parts).symm.trans p.parts_sum
  have hsum_le : a + b ≤ 2 := by nlinarith
  omega

private theorem not_congruence_two :
    ¬ ((Finset.univ.filter fun p : Partition 2 => p.parts.toFinset.card = 2).card +
      (∑ k ∈ (Finset.Icc 1 (Nat.sqrt 2)).filter (fun k => k ^ 2 < 2),
        ArithmeticFunction.sigma 0 (2 - k ^ 2)) +
      ArithmeticFunction.sigma 1 2 / 2 ≡ 0 [MOD 4]) := by
  rw [count_two_sizes_two]
  decide +kernel

end Nat.Partition
