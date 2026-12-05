/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.RandomSamplingErrorBound

/-!
# Tests for the random-sampling bound

* On `6` bits with errors on the first `3`, exactly one of the `20` choices of `3` check bits
  shows no error while all `3` errors fall on the other bits; the theorem applies with `ε = 1 / 3`.
* For `2 * 40` bits and `ε = 1`, the bound is below `1`, whatever the errors.
* The separation `s + ε * n ≤ t` cannot be dropped: on `2` bits, both in error, with `s = 2`,
  `t = 0` and `ε = 3`, every choice of the check bit has the event, while the bound is below `1`.
* Nor can `0 ≤ ε`: on `2` bits, one in error, with `s = 1`, `t = 0` and `ε = -4`, the separation
  holds and half the choices of the check bit have the event, while the bound is `3 / 16`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Sampling.RandomSamplingErrorBound

open Finset MathlibExt.Probability.Sampling.RandomSamplingErrorBound

/-- Six bits, of which the first three are in error. -/
private def errors6 : Finset (Fin 6) := {0, 1, 2}

/-- Only `C = {3, 4, 5}` has no error on the check bits and more than `2` on the other bits. -/
private lemma card_filter_errors6 :
    ((univ.powersetCard 3).filter
      (fun C : Finset (Fin 6) => (C ∩ errors6).card < 1 ∧ 2 < (errors6 \ C).card)).card = 1 := by
  decide

/-- The theorem on this example, with `s = 1`, `t = 2` and `ε = 1 / 3`. -/
private lemma div_choose_le_errors6 :
    (((univ.powersetCard 3).filter
      (fun C : Finset (Fin 6) => (C ∩ errors6).card < 1 ∧ 2 < (errors6 \ C).card)).card : ℝ) /
        ((2 * 3).choose 3) ≤ (2 * 3 + 1) * (2 : ℝ) ^ (-((1 / 3 : ℝ) ^ 2 * (3 : ℕ)) / 4) :=
  card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow (n := 3) univ errors6 1 2
    (1 / 3) (by simp) (subset_univ _) le_rfl (by norm_num) (by norm_num)

/-- The proportion computed directly: one choice out of `(2 * 3).choose 3 = 20`. -/
private lemma div_choose_errors6 :
    (((univ.powersetCard 3).filter
      (fun C : Finset (Fin 6) => (C ∩ errors6).card < 1 ∧ 2 < (errors6 \ C).card)).card : ℝ) /
        ((2 * 3).choose 3) = 1 / 20 := by
  rw [card_filter_errors6]
  norm_num [Nat.choose]

/-- For `2 * 40` bits and `ε = 1`, the bound `81 * 2 ^ (-10)` is below `1`. -/
private lemma div_choose_lt_one_of_forty {α : Type*} [DecidableEq α] (S E : Finset α) (s t : ℕ)
    (hS : S.card = 2 * 40) (hE : E ⊆ S) (hs : 1 ≤ s) (hst : (s : ℝ) + 40 ≤ t) :
    (((S.powersetCard 40).filter
      (fun C => (C ∩ E).card < s ∧ t < (E \ C).card)).card : ℝ) / ((2 * 40).choose 40) < 1 := by
  refine (card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow S E s t 1 hS hE hs
    zero_le_one (by simpa using hst)).trans_lt ?_
  have h : (-((1 : ℝ) ^ 2 * (40 : ℕ)) / 4) = ((-10 : ℤ) : ℝ) := by norm_num
  rw [h, Real.rpow_intCast]
  norm_num

/-- Two bits, both in error. -/
private def errors2 : Finset (Fin 2) := univ

/-- Without `s + ε * n ≤ t` the bound fails: here `s + ε * n = 5 > 0 = t`. -/
private lemma not_div_choose_le_errors2 :
    ¬ (((univ.powersetCard 1).filter
      (fun C : Finset (Fin 2) => (C ∩ errors2).card < 2 ∧ 0 < (errors2 \ C).card)).card : ℝ) /
        ((2 * 1).choose 1) ≤ (2 * 1 + 1) * (2 : ℝ) ^ (-((3 : ℝ) ^ 2 * (1 : ℕ)) / 4) := by
  have hcard : ((univ.powersetCard 1).filter
      (fun C : Finset (Fin 2) => (C ∩ errors2).card < 2 ∧ 0 < (errors2 \ C).card)).card = 2 := by
    decide
  rw [hcard, not_le]
  have h : (2 : ℝ) ^ (-((3 : ℝ) ^ 2 * (1 : ℕ)) / 4) ≤ (2 : ℝ) ^ ((-2 : ℤ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [Real.rpow_intCast] at h
  norm_num [Nat.choose] at h ⊢
  linarith

/-- One of two bits in error. -/
private def errors1 : Finset (Fin 2) := {0}

/-- Without `0 ≤ ε` the bound fails: for `ε = -4`, `s + ε * n = -3 ≤ 0 = t`, but the event, that
the error is not the check bit, has probability `1 / 2`, above `3 * 2 ^ (-4) = 3 / 16`. -/
private lemma not_div_choose_le_errors1 :
    ¬ (((univ.powersetCard 1).filter
      (fun C : Finset (Fin 2) => (C ∩ errors1).card < 1 ∧ 0 < (errors1 \ C).card)).card : ℝ) /
        ((2 * 1).choose 1) ≤ (2 * 1 + 1) * (2 : ℝ) ^ (-((-4 : ℝ) ^ 2 * (1 : ℕ)) / 4) := by
  have hcard : ((univ.powersetCard 1).filter
      (fun C : Finset (Fin 2) => (C ∩ errors1).card < 1 ∧ 0 < (errors1 \ C).card)).card = 1 := by
    decide
  rw [hcard, not_le]
  have h : (-((-4 : ℝ) ^ 2 * (1 : ℕ)) / 4) = ((-4 : ℤ) : ℝ) := by norm_num
  rw [h, Real.rpow_intCast]
  norm_num [Nat.choose]

end MathlibExtTest.Probability.Sampling.RandomSamplingErrorBound
