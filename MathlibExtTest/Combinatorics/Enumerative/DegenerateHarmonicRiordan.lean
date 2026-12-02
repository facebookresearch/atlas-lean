/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan

open MetaMathlibExt

example (lam : ℝ) (hlam : 0 < lam) :
    ∑ k ∈ Finset.range 2,
      (-1 : ℝ) ^ (k + 1) * ((1 : ℕ).choose k : ℝ) * generalizedDegenerateHarmonic lam 1 k = 1 := by
  simpa [add_comm (1 : ℝ) lam, hlam.ne'] using
    degenerateHarmonic_alternating_binomial_sum hlam (n := 1) le_rfl

example :
    ∑ k ∈ Finset.range 3,
      (-1 : ℝ) ^ (k + 1) * ((2 : ℕ).choose k : ℝ) * generalizedDegenerateHarmonic (1 / 2) 1 k =
        3 / 4 := by
  rw [degenerateHarmonic_alternating_binomial_sum (by norm_num) (by decide)]
  norm_num [Ring.choose_eq_smul, Nat.factorial, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, smul_eq_mul]

example (α : ℝ) (n : ℕ) : generalizedDegenerateHarmonic 0 α n = 0 := by
  induction n with
  | zero => exact generalizedDegenerateHarmonic_zero _ _
  | succ n ih => simp [generalizedDegenerateHarmonic_succ, ih]

-- At rank zero and index two, only the middle term of the convolution contributes.
example {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    ∑ k ∈ Finset.range 3, degenerateHarmonicRank lam α k 1 = (1 / α) ^ 2 := by
  rw [degenerateHarmonicRank_succ_partial_sum hlam hα 2 0]
  have hone : generalizedDegenerateHarmonic lam α 1 = 1 / α := by
    rw [generalizedDegenerateHarmonic_succ, generalizedDegenerateHarmonic_zero]
    simp
    field_simp
  simp [Finset.sum_range_succ, degenerateHarmonicRank_zero_right,
    generalizedDegenerateHarmonic_zero, hone, pow_two]

-- At rank zero and index one the only harmonic coefficient contributes.
example {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    degenerateHarmonicRank lam α 1 0 = 1 / α := by
  rw [degenerateHarmonicRank_zero_right, generalizedDegenerateHarmonic_succ,
    generalizedDegenerateHarmonic_zero]
  simp
  field_simp

-- At the next index both ranks contribute to the shifted exponential sum.
example :
    ∑ k ∈ Finset.range 2,
        (-1 : ℝ) ^ k * generalizedFallingFactorial 1 (1 / 2) (k + 1) / (k + 1).factorial *
          degenerateHarmonicRank (1 / 2) 2 2 k = 1 / 2 :=
  degenerateHarmonicRank_shifted_exp_weighted_sum (by norm_num) (by norm_num) 1

private theorem harmonic_one : generalizedDegenerateHarmonic 2 3 1 = 1 / 3 := by
  rw [generalizedDegenerateHarmonic_succ, generalizedDegenerateHarmonic_zero]
  norm_num

private theorem harmonic_two : generalizedDegenerateHarmonic 2 3 2 = 5 / 18 := by
  rw [generalizedDegenerateHarmonic_succ, harmonic_one]
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  simp only [Ring.choose_natCast]
  norm_num [Nat.choose]

-- The first two terms of the alternating diagonal give a negative value at this scale.
example :
    generalizedDegenerateHyperharmonic 2 3 1 2 - generalizedDegenerateHyperharmonic 2 3 2 1 =
      -(1 / 18) := by
  rw [generalizedDegenerateHyperharmonic_succ_index 2 3 1 0,
    generalizedDegenerateHyperharmonic_succ_zero]
  norm_num [generalizedDegenerateHyperharmonic_one, harmonic_one, harmonic_two]

-- At index two the binomial weights are 1 and r + 1 for every order parameter r.
example {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (r : ℕ) :
    generalizedDegenerateHyperharmonic lam α (r + 2) 2 =
      generalizedDegenerateHarmonic lam α 2 +
        (r + 1 : ℝ) * generalizedDegenerateHarmonic lam α 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm 1 r] using
    ((degenerateHyperharmonic_alternating_and_binomial_sums hlam hα 1).2 r).symm

-- At the singleton interval `r = n = 1` the order-two value is just the first harmonic number.
example : generalizedDegenerateHyperharmonic 2 3 2 1 = 1 / 3 := by
  rw [generalizedDegenerateHyperharmonic_succ_index 2 3 1 0,
    generalizedDegenerateHyperharmonic_succ_zero, zero_add, generalizedDegenerateHyperharmonic_one,
    harmonic_one]

-- For `n = 3` and `r = 1`, the order-one partial sums are 1/3, 5/18 and 5/18.
-- The binomial side independently has terms 0, -2/18 and 3/3.
example :
    generalizedDegenerateHyperharmonic 2 3 2 3 = 8 / 9 ∧
      ∑ k ∈ Finset.Icc 1 3,
          (-1 : ℝ) ^ (3 - k) * Ring.choose 2 (3 - k + 1) / (2 * 3 ^ (3 - k + 1)) *
            (k.choose 1 : ℝ) = 8 / 9 := by
  constructor
  · rw [generalizedDegenerateHyperharmonic_succ_index 2 3 1 2,
      generalizedDegenerateHyperharmonic_succ_index 2 3 1 1,
      generalizedDegenerateHyperharmonic_succ_index 2 3 1 0,
      generalizedDegenerateHyperharmonic_succ_zero]
    simp only [generalizedDegenerateHyperharmonic_one, zero_add, harmonic_one]
    rw [generalizedDegenerateHarmonic_succ 2 3 2, harmonic_two]
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
    simp only [Ring.choose_natCast]
    norm_num [Nat.choose]
  · rw [Finset.sum_Icc_succ_top (show 1 ≤ 3 by decide),
      Finset.sum_Icc_succ_top (show 1 ≤ 2 by decide), Finset.Icc_self]
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
    simp only [Ring.choose_natCast]
    norm_num [Nat.choose]

example :
    ∑ k ∈ Finset.Icc 1 3,
        (-1 : ℝ) ^ (3 - k) * Ring.choose 2 (3 - k + 1) / (2 * 3 ^ (3 - k + 1)) *
          (k.choose 1 : ℝ) = generalizedDegenerateHyperharmonic 2 3 2 3 :=
  degenerateHyperharmonic_eq_binomial_sum (by norm_num) (by norm_num) (by decide)
