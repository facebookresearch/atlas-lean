/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.MinimumHypergeometric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Tests for the exact p-value of the minimum hypergeometric score.

* the definitions on small inputs: `b_n`, the label vectors with `B` ones and their count;
* the tails `HGT(b; 3, 1, n)` for the cutoffs `n = 1, 2`, and the scores of the three label
  vectors of length `3` with one `1`: `1/3`, `2/3` and `1`;
* the uniform law on `Λ` is a probability measure when `B ≤ N`;
* the worked example `N = 3`, `B = 1`, `p = 1/3`: `(1, 1)` and `(2, 2)` are rejecting points,
  while `(1, 0)`, `(2, 0)`, `(2, 1)` and `(3, 1)` are not; the recursion gives `Π_R(3, 1) = 2`;
  and the p-value is `1 - 2/3 = 1/3`, the share of the one vector, `(1, 0, 0)`, of score at most
  `1/3`;
* the edge case `N = 1`: there is no cutoff, the score is `⊤`, and both sides of the identity are
  `0`;
* the edge case `B = 0`: the score of the zero vector of length `3` is `1`, and the p-value at
  `p = 1/2` is `0`. -/

open Finset MeasureTheory Domains.Biology.Omics.MinimumHypergeometric

namespace DomainsTest.Biology.Omics.MinimumHypergeometric

/-! ### The definitions on small inputs -/

example : onesAmongTop ![true, false, true] 0 = 0 := by decide
example : onesAmongTop ![true, false, true] 2 = 1 := by decide
example : onesAmongTop ![true, false, true] 3 = 2 := by decide
example : onesAmongTop ![true, false, true] 7 = 2 := by decide

example :
    labelVectors 3 1 = {![true, false, false], ![false, true, false], ![false, false, true]} := by
  decide

example : #(labelVectors 4 2) = 6 := by decide
example : #(labelVectors 4 2) = Nat.choose 4 2 := card_labelVectors 4 2
example : #(labelVectors 2 3) = 0 := by rw [card_labelVectors]; rfl

/-! ### The tails and the scores for `N = 3`, `B = 1` -/

theorem hgt_one_zero : hypergeometricUpperTail 3 1 1 0 = 1 := by
  rw [hypergeometricUpperTail_eq (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Icc_succ_top, Nat.choose]

theorem hgt_one_one : hypergeometricUpperTail 3 1 1 1 = 1 / 3 := by
  rw [hypergeometricUpperTail_eq (by norm_num) (by norm_num)]
  norm_num [Nat.choose]

theorem hgt_two_zero : hypergeometricUpperTail 3 1 2 0 = 1 := by
  rw [hypergeometricUpperTail_eq (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Icc_succ_top, Nat.choose]

theorem hgt_two_one : hypergeometricUpperTail 3 1 2 1 = 2 / 3 := by
  rw [hypergeometricUpperTail_eq (by norm_num) (by norm_num)]
  norm_num [Nat.choose]

theorem hgt_two_two : hypergeometricUpperTail 3 1 2 2 = 0 := by
  rw [hypergeometricUpperTail_eq (by norm_num) (by norm_num)]
  norm_num

-- Outside `n ≤ N` and `B ≤ N` the tail is `0`.
example : hypergeometricUpperTail 2 3 1 0 = 0 := by
  simp [hypergeometricUpperTail]

theorem Ico_one_three : Ico 1 3 = {1, 2} := by decide

example : mHGScore 3 1 ![true, false, false] = ((1 / 3 : ℝ) : WithTop ℝ) := by
  rw [mHGScore, Ico_one_three, Finset.inf_insert, Finset.inf_singleton,
    show onesAmongTop ![true, false, false] 1 = 1 by decide,
    show onesAmongTop ![true, false, false] 2 = 1 by decide, hgt_one_one, hgt_two_one,
    ← WithTop.coe_inf, inf_eq_left.2 (by norm_num)]

example : mHGScore 3 1 ![false, true, false] = ((2 / 3 : ℝ) : WithTop ℝ) := by
  rw [mHGScore, Ico_one_three, Finset.inf_insert, Finset.inf_singleton,
    show onesAmongTop ![false, true, false] 1 = 0 by decide,
    show onesAmongTop ![false, true, false] 2 = 1 by decide, hgt_one_zero, hgt_two_one,
    ← WithTop.coe_inf, inf_eq_right.2 (by norm_num)]

example : mHGScore 3 1 ![false, false, true] = ((1 : ℝ) : WithTop ℝ) := by
  rw [mHGScore, Ico_one_three, Finset.inf_insert, Finset.inf_singleton,
    show onesAmongTop ![false, false, true] 1 = 0 by decide,
    show onesAmongTop ![false, false, true] 2 = 0 by decide, hgt_one_zero, hgt_two_zero,
    ← WithTop.coe_inf, inf_idem]

/-! ### The uniform law on the label vectors -/

theorem isProbabilityMeasure_labelVectors {N B : ℕ} (hB : B ≤ N) :
    IsProbabilityMeasure (Measure.uniformOfFinset (labelVectors N B)) := by
  have hC : (#(labelVectors N B) : ENNReal) ≠ 0 := by
    rw [card_labelVectors]
    exact_mod_cast (Nat.choose_pos hB).ne'
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simpa using ENNReal.div_self hC (ENNReal.natCast_ne_top _)

example : IsProbabilityMeasure (Measure.uniformOfFinset (labelVectors 3 1)) :=
  isProbabilityMeasure_labelVectors (by norm_num)

/-! ### The worked example `N = 3`, `B = 1`, `p = 1/3` -/

example : (1, 1) ∈ rejectingSet 3 1 (1 / 3) := by
  simp [rejectingSet, hgt_one_one]

example : (2, 2) ∈ rejectingSet 3 1 (1 / 3) := by
  simp [rejectingSet, hgt_two_two]

example : (1, 0) ∉ rejectingSet 3 1 (1 / 3) := by
  norm_num [rejectingSet, hgt_one_zero]

example : (2, 0) ∉ rejectingSet 3 1 (1 / 3) := by
  norm_num [rejectingSet, hgt_two_zero]

example : (2, 1) ∉ rejectingSet 3 1 (1 / 3) := by
  norm_num [rejectingSet, hgt_two_one]

example : (3, 1) ∉ rejectingSet 3 1 (1 / 3) := by
  simp [rejectingSet]

theorem avoidingPathCount_example : avoidingPathCount 3 1 (1 / 3) 3 1 = 2 := by
  have h00 := avoidingPathCount_zero_zero 3 1 (1 / 3)
  have hneg : avoidingPathCount 3 1 (1 / 3) 0 (-1) = 0 :=
    avoidingPathCount_of_neg_or_lt (Or.inl (by norm_num))
  have hneg1 : avoidingPathCount 3 1 (1 / 3) 1 (-1) = 0 :=
    avoidingPathCount_of_neg_or_lt (Or.inl (by norm_num))
  have h11 : avoidingPathCount 3 1 (1 / 3) 1 1 = 0 := by
    have := avoidingPathCount_of_mem (N := 3) (B := 1) (p := 1 / 3) (n := 1) (b := 1)
      (by simp [rejectingSet, hgt_one_one])
    rwa [Nat.cast_one] at this
  have h10 : avoidingPathCount 3 1 (1 / 3) 1 0 = 1 := by
    have := avoidingPathCount_succ (N := 3) (B := 1) (p := 1 / 3) (n := 0) (b := 0)
      (by norm_num [rejectingSet, hgt_one_zero])
    simp only [Nat.cast_zero, zero_add, zero_sub, h00, hneg] at this
    exact this
  have h21 : avoidingPathCount 3 1 (1 / 3) 2 1 = 1 := by
    have := avoidingPathCount_succ (N := 3) (B := 1) (p := 1 / 3) (n := 1) (b := 1)
      (by norm_num [rejectingSet, hgt_two_one])
    simp only [Nat.reduceAdd, Nat.cast_one, sub_self, h11, h10] at this
    exact this
  have h20 : avoidingPathCount 3 1 (1 / 3) 2 0 = 1 := by
    have := avoidingPathCount_succ (N := 3) (B := 1) (p := 1 / 3) (n := 1) (b := 0)
      (by norm_num [rejectingSet, hgt_two_zero])
    simp only [Nat.reduceAdd, Nat.cast_zero, zero_sub, h10, hneg1] at this
    exact this
  have := avoidingPathCount_succ (N := 3) (B := 1) (p := 1 / 3) (n := 2) (b := 1)
    (by simp [rejectingSet])
  simp only [Nat.reduceAdd, Nat.cast_one, sub_self, h21, h20] at this
  exact this

example :
    (Measure.uniformOfFinset (labelVectors 3 1)).real {v | mHGScore 3 1 v ≤ ((1 / 3 : ℝ))} =
      1 / 3 := by
  rw [measureReal_mHGScore_le (by norm_num), Nat.cast_one, avoidingPathCount_example]
  norm_num [Nat.choose]

-- The same value from the main theorem, at `p = 1/3 ∈ [0, 1]`.
example :
    (Measure.uniformOfFinset (labelVectors 3 1)).real {v | mHGScore 3 1 v ≤ ((1 / 3 : ℝ))} =
      1 / 3 := by
  rw [(mHGScore_exact_pValue (by norm_num) (by norm_num) (by norm_num)).1, Nat.cast_one,
    avoidingPathCount_example]
  norm_num [Nat.choose]

/-! ### The edge case `N = 1` -/

example (B : ℕ) (v : Fin 1 → Bool) : mHGScore 1 B v = ⊤ := by
  simp [mHGScore]

example (B : ℕ) (p : ℝ) :
    (Measure.uniformOfFinset (labelVectors 1 B)).real {v | mHGScore 1 B v ≤ p} = 0 := by
  simp [mHGScore]

example (B : ℕ) (hB : B ≤ 1) (p : ℝ) :
    1 - (avoidingPathCount 1 B p 1 B : ℝ) / Nat.choose 1 B = 0 := by
  have hR : ∀ b : ℕ, (1, b) ∉ rejectingSet 1 B p := fun b => by simp [rejectingSet]
  interval_cases B
  · have := avoidingPathCount_succ (n := 0) (b := 0) (hR 0)
    simp [avoidingPathCount_zero_zero, avoidingPathCount_of_neg_or_lt] at this
    simp [this]
  · have := avoidingPathCount_succ (n := 0) (b := 1) (hR 1)
    simp [avoidingPathCount_zero_zero, avoidingPathCount_of_neg_or_lt] at this
    simp [this]

/-! ### The edge case `B = 0` -/

theorem hgt_zero {n : ℕ} (hn : n ≤ 3) : hypergeometricUpperTail 3 0 n 0 = 1 := by
  rw [hypergeometricUpperTail_eq hn (by norm_num)]
  simp

example : mHGScore 3 0 ![false, false, false] = ((1 : ℝ) : WithTop ℝ) := by
  rw [mHGScore, Ico_one_three, Finset.inf_insert, Finset.inf_singleton,
    show onesAmongTop ![false, false, false] 1 = 0 by decide,
    show onesAmongTop ![false, false, false] 2 = 0 by decide, hgt_zero (by norm_num),
    hgt_zero (by norm_num), inf_idem]

example :
    (Measure.uniformOfFinset (labelVectors 3 0)).real {v | mHGScore 3 0 v ≤ ((1 / 2 : ℝ))} =
      0 := by
  have hR : ∀ n, (n + 1, 0) ∉ rejectingSet 3 0 (1 / 2) := fun n ⟨_, hlt, hle⟩ => by
    rw [hgt_zero (by omega)] at hle
    norm_num at hle
  have hneg : ∀ n, avoidingPathCount 3 0 (1 / 2) n (-1) = 0 := fun n =>
    avoidingPathCount_of_neg_or_lt (Or.inl (by norm_num))
  have hstep : ∀ n, avoidingPathCount 3 0 (1 / 2) (n + 1) 0 =
      avoidingPathCount 3 0 (1 / 2) n 0 := fun n => by
    have := avoidingPathCount_succ (n := n) (b := 0) (hR n)
    simp only [Nat.cast_zero, zero_sub, hneg, add_zero] at this
    exact this
  rw [measureReal_mHGScore_le (by norm_num), Nat.cast_zero, hstep, hstep, hstep,
    avoidingPathCount_zero_zero]
  norm_num

end DomainsTest.Biology.Omics.MinimumHypergeometric
