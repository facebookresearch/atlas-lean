/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan

open MetaMathlibExt

private theorem harmonic_one {lam α : ℝ} (hlam : lam ≠ 0) (hα : α ≠ 0) :
    generalizedDegenerateHarmonic lam α 1 = 1 / α := by
  rw [generalizedDegenerateHarmonic_succ lam α 0]
  simp [generalizedDegenerateHarmonic_zero]
  field_simp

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
  norm_num [Finset.sum_range_succ, degenerateHarmonicRank_zero_right,
    generalizedDegenerateHarmonic_zero, harmonic_one hlam.ne' hα.ne', pow_two]

-- The shifted weight at rank zero is one, including at the smallest index.
example {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    degenerateHarmonicRank lam α 1 0 = 1 / α := by
  simpa [generalizedFallingFactorial_eq_prod, Finset.prod_range_succ] using
    degenerateHarmonicRank_shifted_exp_weighted_sum hlam hα 0

-- At the next index both ranks contribute, with shifted weights 1 and -1/4.
example : degenerateHarmonicRank (1 / 2) 2 2 0 - degenerateHarmonicRank (1 / 2) 2 2 1 / 4 =
    1 / 2 := by
  have h := degenerateHarmonicRank_shifted_exp_weighted_sum
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 2 by norm_num) 1
  norm_num [Finset.sum_range_succ, generalizedFallingFactorial_eq_prod, Finset.prod_range_succ,
    Nat.factorial] at h
  linarith

-- The first two terms of the alternating diagonal give a negative value at this scale.
private theorem alternating_diagonal_two :
    generalizedDegenerateHyperharmonic 2 3 1 2 - generalizedDegenerateHyperharmonic 2 3 2 1 =
      -(1 / 18) := by
  have h := (degenerateHyperharmonic_alternating_and_binomial_sums
    (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 3 by norm_num) 0).2 0
  have hchoose : Ring.choose (2 : ℝ) 2 = 1 := by
    simpa using Ring.choose_natCast (R := ℝ) 2 2
  have h₂ : generalizedDegenerateHarmonic 2 3 2 = 5 / 18 := by
    rw [generalizedDegenerateHarmonic_succ 2 3 1, hchoose, harmonic_one (by norm_num) (by norm_num)]
    norm_num
  norm_num [Finset.sum_range_succ] at h
  rw [generalizedDegenerateHyperharmonic_one, ← h, h₂,
    harmonic_one (by norm_num) (by norm_num)]
  norm_num

example : degenerateDaehee 2 1 = 1 / 2 := by
  have h := (degenerateHyperharmonic_alternating_and_binomial_sums
    (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 3 by norm_num) 1).1
  norm_num [Finset.sum_range_succ] at h
  linarith [alternating_diagonal_two]

-- At index two the binomial weights are 1 and r + 1 for every order parameter r.
example {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (r : ℕ) :
    generalizedDegenerateHyperharmonic lam α (r + 2) 2 =
      generalizedDegenerateHarmonic lam α 2 +
        (r + 1 : ℝ) * generalizedDegenerateHarmonic lam α 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm 1 r] using
    ((degenerateHyperharmonic_alternating_and_binomial_sums hlam hα 1).2 r).symm

-- At λ = 1 and α = 2 the rank-zero values at indices one and two are both 1/2.
-- The first positive-rank term at index two is (1/2)^2, with unshifted weight -1.
private theorem harmonic_one_two : generalizedDegenerateHarmonic 1 2 1 = 1 / 2 :=
  harmonic_one (by norm_num) (by norm_num)

private theorem harmonic_two_two : generalizedDegenerateHarmonic 1 2 2 = 1 / 2 := by
  have hchoose : Ring.choose (1 : ℝ) 2 = 0 := by
    simpa using Ring.choose_natCast (R := ℝ) 1 2
  rw [generalizedDegenerateHarmonic_succ 1 2 1, hchoose, harmonic_one_two]
  norm_num

private theorem rank_one_two : degenerateHarmonicRank 1 2 2 1 = 1 / 4 := by
  rw [degenerateHarmonicRank_succ 1 2 2 0]
  norm_num [Finset.sum_range_succ, degenerateHarmonicTerm_zero,
    degenerateHarmonicTerm_one (by norm_num : (1 : ℝ) ≠ 0), degenerateHarmonicRank_zero_left,
    degenerateHarmonicRank_zero_right, generalizedDegenerateHarmonic_zero, harmonic_one_two]

example :
    (∑ k ∈ Finset.range 1, (-1 : ℝ) ^ k * generalizedFallingFactorial 1 1 k / k.factorial *
      degenerateHarmonicRank 1 2 1 k) = 1 / 2 ∧
    generalizedDegenerateHarmonic 1 2 1 - generalizedDegenerateHarmonic 1 2 0 / 2 = 1 / 2 := by
  constructor <;> norm_num [Finset.sum_range_succ, generalizedFallingFactorial_eq_prod,
    degenerateHarmonicRank_zero_right, generalizedDegenerateHarmonic_zero, harmonic_one_two]

example :
    (∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * generalizedFallingFactorial 1 1 k / k.factorial *
      degenerateHarmonicRank 1 2 2 k) = 1 / 4 ∧
    generalizedDegenerateHarmonic 1 2 2 - generalizedDegenerateHarmonic 1 2 1 / 2 = 1 / 4 := by
  constructor <;> norm_num [Finset.sum_range_succ, generalizedFallingFactorial_eq_prod,
    Finset.prod_range_succ, rank_one_two, degenerateHarmonicRank_zero_right, harmonic_one_two,
    harmonic_two_two]

example :
    ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * generalizedFallingFactorial 1 1 k / k.factorial *
        degenerateHarmonicRank 1 2 2 k =
      generalizedDegenerateHarmonic 1 2 2 - generalizedDegenerateHarmonic 1 2 1 / 2 :=
  degenerateHarmonicRank_exp_weighted_sum (by norm_num) (by norm_num) 1

private theorem harmonic_two : generalizedDegenerateHarmonic 2 3 2 = 5 / 18 := by
  have hone : generalizedDegenerateHarmonic 2 3 1 = 1 / 3 :=
    harmonic_one (by norm_num) (by norm_num)
  rw [generalizedDegenerateHarmonic_succ, hone]
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  simp only [Ring.choose_natCast]
  norm_num [Nat.choose]

-- At `r = n = 1`, the one binomial term is 2 / (2 * 3), and the first harmonic term is 1/3.
example :
    generalizedDegenerateHyperharmonic 2 3 2 1 = 1 / 3 ∧
      ∑ k ∈ Finset.Icc 1 1,
          (-1 : ℝ) ^ (1 - k) * Ring.choose 2 (1 - k + 1) / (2 * 3 ^ (1 - k + 1)) *
            (k.choose 1 : ℝ) = 1 / 3 := by
  constructor
  · rw [generalizedDegenerateHyperharmonic_succ_succ 2 3 1 0,
      generalizedDegenerateHyperharmonic_succ_zero, zero_add,
      generalizedDegenerateHyperharmonic_one,
      harmonic_one (lam := 2) (α := 3) (by norm_num) (by norm_num)]
  · rw [Finset.Icc_self, Finset.sum_singleton, ← Nat.cast_ofNat (R := ℝ) (n := 2)]
    simp only [Ring.choose_natCast]
    norm_num [Nat.choose]

example :
    ∑ k ∈ Finset.Icc 1 1,
        (-1 : ℝ) ^ (1 - k) * Ring.choose 2 (1 - k + 1) / (2 * 3 ^ (1 - k + 1)) *
          (k.choose 1 : ℝ) = generalizedDegenerateHyperharmonic 2 3 2 1 :=
  degenerateHyperharmonic_eq_binomial_sum (by norm_num) (by norm_num) (n := 1) (r := 1) le_rfl

-- For `n = 3` and `r = 1`, the order-one partial sums are 1/3, 5/18 and 5/18.
-- The binomial side independently has terms 0, -2/18 and 3/3.
example :
    generalizedDegenerateHyperharmonic 2 3 2 3 = 8 / 9 ∧
      ∑ k ∈ Finset.Icc 1 3,
          (-1 : ℝ) ^ (3 - k) * Ring.choose 2 (3 - k + 1) / (2 * 3 ^ (3 - k + 1)) *
            (k.choose 1 : ℝ) = 8 / 9 := by
  constructor
  · rw [generalizedDegenerateHyperharmonic_succ_succ 2 3 1 2,
      generalizedDegenerateHyperharmonic_succ_succ 2 3 1 1,
      generalizedDegenerateHyperharmonic_succ_succ 2 3 1 0,
      generalizedDegenerateHyperharmonic_succ_zero]
    simp only [generalizedDegenerateHyperharmonic_one, zero_add,
      harmonic_one (lam := 2) (α := 3) (by norm_num) (by norm_num)]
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
