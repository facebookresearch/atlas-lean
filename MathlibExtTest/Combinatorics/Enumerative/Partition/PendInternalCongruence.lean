/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PendInternalCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen

/-! # No fixed number of final ternary digits determines the PEND residue -/

open MetaMathlibExt

private lemma pend_one : pendCount 1 = 1 := by
  rw [pendCount, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_unique]
  intro p _
  rw [Nat.Partition.partition_one_parts]
  exact isPondParts_isPendParts_examples.2.2.2.2.1

-- The indices 1 and 19 start with different count residues. Each application of the
-- internal congruence appends 01 in base three and preserves both residues.
private lemma seeds (k : ℕ) : ∃ i j : ℕ, k ≤ i ∧ k ≤ j ∧ i ≡ j [MOD 9 ^ k] ∧
    pendCount (3 * i + 1) ≡ 1 [MOD 3] ∧ pendCount (3 * j + 1) ≡ 0 [MOD 3] := by
  induction k with
  | zero =>
    exact ⟨0, 6, by decide, by decide, by decide, by simp [pend_one, Nat.ModEq],
      pendCount_twentySeven_mul_add_nineteen 0⟩
  | succ k ih =>
    obtain ⟨i, j, hi, hj, h, ha, hb⟩ := ih
    refine ⟨9 * i + 3, 9 * j + 3, by omega, by omega, ?_, ?_, ?_⟩
    · simpa only [pow_succ', Nat.mul_comm (9 ^ k) 9] using (h.mul_left' 9).add_right 3
    · simpa only [show 3 * (9 * i + 3) + 1 = 27 * i + 10 by omega] using
        (pendCount_internal_congruence i).trans ha
    · simpa only [show 3 * (9 * j + 3) + 1 = 27 * j + 10 by omega] using
        (pendCount_internal_congruence j).trans hb

example (digits cutoff : ℕ) : ∃ a ≥ cutoff, ∃ b ≥ cutoff,
    a ≡ b [MOD 3 ^ digits] ∧ pendCount a ≡ 1 [MOD 3] ∧ pendCount b ≡ 0 [MOD 3] := by
  obtain ⟨i, j, hi, hj, h, ha, hb⟩ := seeds (digits + cutoff)
  have hd : 3 ^ digits ∣ 9 ^ (digits + cutoff) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul]
    exact pow_dvd_pow 3 (by omega)
  exact ⟨3 * i + 1, by omega, 3 * j + 1, by omega, ((h.of_dvd hd).mul_left 3).add_right 1, ha, hb⟩
