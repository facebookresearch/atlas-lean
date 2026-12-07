/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsComplete

/-!
# Tests for counting base phi representations
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiRepresentationsComplete

open MetaMathlibExt

-- Positive test for `knottExpansionCount_eq_of_recursion`:
-- `3` has Bergman support `{-2, 2}` with odd gap `s₁ = 3`, giving `r₁ = (3 + 1)/2 + 1 = 3`.
example : (knottExpansionCount 3 : ℤ) = 3 := by
  let p (k : ℕ) : ℤ := if k = 0 then -2 else 2
  let r (k : ℕ) : ℤ := if k = 0 then 1 else 3
  have hpos : (Finset.range (1 + 1)).image p = {2, -2} := by decide
  have hφ : φ + φ ^ (-2 : ℤ) = (2 : ℝ) := by
    simpa only [basePhiValue_eq_sum, Finset.sum_pair (by decide : (1 : ℤ) ≠ -2), zpow_one]
      using basePhiValue_one_neg_two
  have hval : basePhiValue ((Finset.range (1 + 1)).image p) = (3 : ℝ) := by
    rw [hpos, basePhiValue_eq_sum, Finset.sum_pair (by decide), zpow_ofNat, Real.goldenRatio_sq]
    linarith only [hφ]
  change (knottExpansionCount 3 : ℤ) = r 1
  refine knottExpansionCount_eq_of_recursion 3 (by decide) 1 p ?_ hval (fun _ => 3) ?_ r rfl ?_ ?_
  · intro k hk
    have : k = 0 := by omega
    subst k; decide
  · intro k hk1 hk2
    have : k = 1 := by omega
    subst k; decide
  · intro _
    exact ⟨fun ⟨a, ha⟩ => by omega, fun _ => by decide⟩
  · intro k hk1 hk2
    omega

-- Positive test for `knottExpansionCount_fib`:
-- `F_4 = 3` and `F_5 = 5` have 3 and 5 Knott expansions respectively.
example : knottExpansionCount 3 = 3 ∧ knottExpansionCount 5 = 5 :=
  ⟨knottExpansionCount_fib 4 (by decide), knottExpansionCount_fib 5 (by decide)⟩

-- Positive test for `bergman_tail_parity_iff_lucasInterval`:
-- `2 ∈ [L_1 + 1, L_2 - 1]` has even tail gap `s = 2`, while `3 ∈ [L_2, L_3]` has odd `s = 3`.
example : Even (2 : ℕ) ∧ Odd (3 : ℕ) := by
  have h2 : Even (2 : ℕ) :=
    (bergman_tail_parity_iff_lucasInterval 2 le_rfl isBergmanExpansion_one_neg_two
      (by rw [basePhiValue_one_neg_two]; norm_num) (-2) 2 (by decide)).2.mp ⟨0, by decide⟩
  have h1 : φ⁻¹ = φ - 1 := by
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring
  have hinv : φ ^ (-2 : ℤ) = 2 - φ := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_ofNat, ← inv_pow, h1]
    linear_combination Real.goldenRatio_sq
  have hval3 : basePhiValue ({-2, 2} : Finset ℤ) = ((3 : ℕ) : ℝ) := by
    rw [basePhiValue, Finset.sum_pair (by decide), zpow_ofNat, hinv]
    linear_combination Real.goldenRatio_sq
  have hS3 : IsBergmanExpansion ({-2, 2} : Finset ℤ) := by
    unfold IsBergmanExpansion
    decide
  have h3 : Odd (3 : ℕ) :=
    (bergman_tail_parity_iff_lucasInterval 3 (by decide) hS3 hval3 (-2) 3 (by decide)).1.mp
      ⟨1, by decide⟩
  exact ⟨h2, h3⟩

-- Negative boundary test (`knottExpansionCount_fib` fails at `n = 0`, violating `1 ≤ n`):
-- `F_0 = 0` has the empty Knott expansion `∅`, so `knottExpansionCount 0 = 1 ≠ 0 = F_0`.
example : knottExpansionCount (Nat.fib 0) ≠ Nat.fib 0 := by
  have h0 : knottExpansions 0 = {∅} := by
    ext S
    simp only [knottExpansions, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero]
    constructor
    · rintro ⟨hval, _⟩
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < φ ^ i := zpow_pos Real.goldenRatio_pos i
      have hle := BasePhiRepresentations.value_pow_le_of_mem hi
      linarith
    · rintro rfl
      exact ⟨basePhiValue_empty, fun m hm => by simp at hm⟩
  rw [Nat.fib_zero, knottExpansionCount, h0, Set.ncard_singleton]
  decide

end MathlibExtTest.NumberTheory.Digits.BasePhiRepresentationsComplete
