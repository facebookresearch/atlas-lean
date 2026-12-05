/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTD

namespace MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTD

open MetaMathlibExt
open scoped Pointwise

private theorem exists_le_two_iff {P : ℕ → Prop} :
    (∃ j, j ≤ 2 ∧ P j) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨j, hj, h⟩
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩

-- Smallest case: `I_3 ∪ {4, 6, 8}`.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet ((4 : ℕ) : ℝ) 2 ((2 : ℕ) : ℝ)) :=
  not_isMSTDSet_intervalAP_nat_of_le_two_mul_sub_two 3 2 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- Larger gap and step: `I_5 ∪ {8, 12, 16, 20}`.
example : ¬ IsMSTDSet (realIntervalSet 5 ∪ realAPSet ((8 : ℕ) : ℝ) 3 ((4 : ℕ) : ℝ)) :=
  not_isMSTDSet_intervalAP_nat_of_le_two_mul_sub_two 5 3 4 8
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- Start strictly inside the window `[6, 8]`, with disjoint cross-sum blocks:
-- `I_5 ∪ {7, 12, 17}`.
example : ¬ IsMSTDSet (realIntervalSet 5 ∪ realAPSet ((7 : ℕ) : ℝ) 2 ((5 : ℕ) : ℝ)) :=
  not_isMSTDSet_intervalAP_nat_of_le_two_mul_sub_two 5 2 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The smallest instance of the hypotheses is the set $\{0, 1, 2, 3, 5, 7\}$, whose
progression starts at $x = n$, directly after the interval. -/
example : realIntervalSet 3 ∪ realAPSet 3 2 2 = {0, 1, 2, 3, 5, 7} := by
  ext y
  simp only [Finset.mem_union, mem_realIntervalSet, mem_realAPSet_iff,
    show ∀ i : ℕ, i < 3 ↔ i ≤ 2 from fun _ => Nat.lt_succ_iff, exists_le_two_iff,
    Finset.mem_insert, Finset.mem_singleton]
  norm_num [eq_comm, or_assoc]

/-- The smallest instance of the hypotheses, $I_3 \cup J(3, 2, 2)$, is not an MSTD set. -/
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 3 2 2) := by
  simpa using not_isMSTDSet_intervalAP_nat_of_lt 3 2 2 3 le_rfl le_rfl le_rfl (by decide)

/-- A progression starting far after the interval, with step larger than the interval, is
covered as well. -/
example : ¬ IsMSTDSet (realIntervalSet 4 ∪ realAPSet 9 3 5) := by
  simpa using not_isMSTDSet_intervalAP_nat_of_lt 4 3 5 9 (by decide) (by decide) (by decide)
    (by decide)

-- Compute in the integer lattice after scaling; division by a nonzero real preserves counts.
private theorem counts_image_div (c : ℝ) (hc : c ≠ 0) (T : Finset ℤ) :
    let S := T.image (fun i : ℤ => (i : ℝ) / c)
    (S + S).card = (T + T).card ∧ (S - S).card = (T - T).card := by
  let f (i : ℤ) : ℝ := (i : ℝ) / c
  have hf : Function.Injective f := by
    intro i j h
    exact Int.cast_injective ((div_left_inj₀ hc).mp h)
  have hadd : (T + T).image f = T.image f + T.image f :=
    Finset.image_image₂_distrib (f := (· + ·)) (f' := (· + ·)) fun i j => by
      simp only [f, Int.cast_add, add_div]
  have hsub : (T - T).image f = T.image f - T.image f :=
    Finset.image_image₂_distrib (f := (· - ·)) (f' := (· - ·)) fun i j => by
      simp only [f, Int.cast_sub, sub_div]
  change (T.image f + T.image f).card = _ ∧ (T.image f - T.image f).card = _
  rw [← hadd, ← hsub, Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hf]
  exact ⟨rfl, rfl⟩

-- First size regime: m = 2 < q = 3, and the progression hits 3 at index 1.
example :
    let A := realIntervalSet 3 ∪ realAPSet (8 / 3) 2 (1 / 3)
    (A + A).card = 16 ∧ (A - A).card = 21 := by
  intro A
  let T : Finset ℤ := {0, 3, 6, 8, 9, 10}
  have hA : A = T.image (fun i : ℤ => (i : ℝ) / 3) := by
    ext y
    simp only [A, T, Finset.mem_union, mem_realIntervalSet, mem_realAPSet_iff,
      show ∀ i : ℕ, i < 3 ↔ i ≤ 2 from fun _ => Nat.lt_succ_iff, exists_le_two_iff,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    norm_num [or_and_right, exists_or, or_assoc]
  rw [hA]
  obtain ⟨hs, hd⟩ := counts_image_div 3 (by norm_num) T
  rw [hs, hd]
  decide

-- Second size regime: m = q = 2, qd = 3 > 2, and the progression hits 5 at index 1.
example :
    let A := realIntervalSet 3 ∪ realAPSet (7 / 2) 2 (3 / 2)
    (A + A).card = 17 ∧ (A - A).card = 23 := by
  intro A
  let T : Finset ℤ := {0, 2, 4, 7, 10, 13}
  have hA : A = T.image (fun i : ℤ => (i : ℝ) / 2) := by
    ext y
    simp only [A, T, Finset.mem_union, mem_realIntervalSet, mem_realAPSet_iff,
      show ∀ i : ℕ, i < 3 ↔ i ≤ 2 from fun _ => Nat.lt_succ_iff, exists_le_two_iff,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    norm_num [or_and_right, exists_or, or_assoc]
  rw [hA]
  obtain ⟨hs, hd⟩ := counts_image_div 2 (by norm_num) T
  rw [hs, hd]
  decide

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (8 / 3) 2 (1 / 3)) := by
  refine not_isMSTDSet_intervalAP_real_rat_diff_of_exists_nat 3 2 (8 / 3) (1 / 3)
    (by decide) ?_ 0 1 3 (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num) ?_ (Or.inl (by decide))
  · rintro ⟨k, hk⟩
    have h : (k : ℝ) * 3 = 8 := by linarith
    have h' : k * 3 = 8 := by exact_mod_cast h
    omega
  · exact ⟨1, by decide, by decide, 3, by norm_num⟩

-- At m = q = 2 and qd = 1 ≤ 2, scaling by 2 gives the set {0, 2, 4, 5, 6, 7}.
example :
    let A := realIntervalSet 3 ∪ realAPSet (5 / 2) 2 (1 / 2)
    (A + A).card = 13 ∧ (A - A).card = 15 := by
  intro A
  let T : Finset ℤ := {0, 2, 4, 5, 6, 7}
  have hA : A = T.image (fun i : ℤ => (i : ℝ) / 2) := by
    ext y
    simp only [A, T, Finset.mem_union, mem_realIntervalSet, mem_realAPSet_iff,
      show ∀ i : ℕ, i < 3 ↔ i ≤ 2 from fun _ => Nat.lt_succ_iff, exists_le_two_iff,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    norm_num [or_and_right, exists_or, or_assoc]
  rw [hA]
  obtain ⟨hs, hd⟩ := counts_image_div 2 (by norm_num) T
  rw [hs, hd]
  decide

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (5 / 2) 2 (1 / 2)) := by
  refine not_isMSTDSet_intervalAP_real_rat_diff_of_le 3 2 (5 / 2) (1 / 2)
    (by decide) ?_ 0 1 2 (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by decide)
  rintro ⟨k, hk⟩
  have h : (k : ℝ) * 2 = 5 := by linarith
  have h' : k * 2 = 5 := by exact_mod_cast h
  omega

end MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTD
