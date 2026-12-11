/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondInternalCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.Counting
import Mathlib.Tactic.Ring

/-! # Iterating the internal congruence on a nonzero residue class -/

open MetaMathlibExt

-- On indices 3n+2 the transformation is x ↦ 9x−1, or n ↦ 9n+5 on the parameter.
private def parameter (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => 9 * parameter n k + 5

private lemma orbit (n k : ℕ) :
    8 * (3 * parameter n k + 2) = 9 ^ k * (24 * n + 15) + 1 ∧
      pondCount (3 * parameter n k + 2) ≡ pondCount (3 * n + 2) [MOD 3] := by
  induction k with
  | zero => exact ⟨by simp [parameter]; ring, Nat.ModEq.refl _⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · simp only [parameter, pow_succ]
      nlinarith only [ih.1]
    · rw [parameter, show 3 * (9 * parameter n k + 5) + 2 = 27 * parameter n k + 17 by ring]
      exact (pondCount_internal_congruence _).trans ih.2

private lemma pond_two : pondCount 2 = 2 := by
  have hc := Nat.Partition.mul_card_eq_sum 2
  simp [show Finset.Icc 1 2 = {1, 2} by decide] at hc
  rw [pondCount, Finset.filter_true_of_mem, Finset.card_univ]
  · omega
  · intro p _ i hi hodd
    obtain rfl : i = 1 := by
      have := p.le_of_mem_parts hi; have := p.parts_pos hi; obtain ⟨k, hk⟩ := hodd; omega
    let q := Nat.Partition.partitionWithPartEquiv (n := 2) (a := 1) (by decide) (by decide) ⟨p, hi⟩
    have hq : p.parts.erase 1 = {1} := Nat.Partition.partition_one_parts q
    rw [← Multiset.cons_erase hi, hq]; decide

-- Both partitions of 2 satisfy the restriction, hence the counts at 2, 17, 152, ...
-- remain 2 modulo 3, rather than vanishing as in a Ramanujan-type congruence.
example (k : ℕ) : pondCount ((15 * 9 ^ k + 1) / 8) ≡ 2 [MOD 3] := by
  obtain ⟨h, c⟩ := orbit 0 k
  have eq : (15 * 9 ^ k + 1) / 8 = 3 * parameter 0 k + 2 := by omega
  rw [eq]
  simpa only [Nat.mul_zero, Nat.zero_add, pond_two] using c
