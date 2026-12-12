/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.BinomialHarmonicStirling

open Finset MetaMathlibExt Complex

-- At exponent zero the k = 0 term survives, and only one Stirling term remains.
example (n : ℕ) (t : ℂ) (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * Ring.choose t (n - k) *
        (digamma (t + 1) - digamma (t - n + k + 1)) =
      (-1) ^ n * (Ring.choose ((n : ℂ) - t) n *
        (digamma (-t + 1) - digamma (n - t + 1))) := by
  simpa using sum_choose_sub_harmonic_diff_stirling n 0 t ht

-- For n = 2 and r = 3, the truncated sum has a single nonzero term at k = 1.
example : ∑ k ∈ range 3, (-1 : ℂ) ^ k * Ring.choose I (2 - k) * (k : ℂ) ^ 3 *
    (digamma (I + 1) - digamma (I - 2 + k + 1)) = -1 := by
  have hI (m : ℤ) : I ≠ m := fun h => by simpa using congrArg im h
  have h := sum_choose_sub_harmonic_diff_stirling 2 3 I hI
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  norm_num [sum_range_succ, Nat.stirlingSecond, Ring.choose_one_right]
  have hp (m : ℕ) : 2 - I ≠ -(m : ℂ) := fun h => by simpa using congrArg im h
  rw [show 1 - I + 1 = 2 - I by ring, digamma_apply_add_one _ hp]
  have hn : 2 - I ≠ 0 := by simpa using hp 0
  field_simp
  ring

-- At exponent zero the dual identity has only the constant Stirling term.
example (n : ℕ) (t : ℂ) (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (n - k) * Ring.choose ((n : ℂ) - t) (n - k) *
        (digamma (k - t + 1) - digamma (n - t + 1)) =
      Ring.choose t n * (digamma (t + 1) - digamma (t - n + 1)) := by
  simpa using sum_choose_sub_harmonic_diff_stirling_dual n 0 t ht

-- Here r > n, and the term at k = 1 gives 1 by the digamma recurrence.
example : ∑ k ∈ range 3, (-1 : ℂ) ^ (2 - k) * Ring.choose (2 - I) (2 - k) * (k : ℂ) ^ 3 *
    (digamma (k - I + 1) - digamma (2 - I + 1)) = 1 := by
  have hI (m : ℤ) : I ≠ m := fun h => by simpa using congrArg im h
  have h := sum_choose_sub_harmonic_diff_stirling_dual 2 3 I hI
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  norm_num [sum_range_succ, Nat.stirlingSecond, Ring.choose_one_right]
  have hp (m : ℕ) : I ≠ -(m : ℂ) := fun h => by simpa using congrArg im h
  rw [show I - 2 + 1 + 1 = I by ring, digamma_apply_add_one _ hp]
  field_simp [Complex.I_ne_zero]
  ring

private theorem chooseStep (z : ℂ) (k : ℕ) :
    Ring.choose z (k + 1) = Ring.choose z k * (z - k) / ((k : ℂ) + 1) := by
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k)).mpr
  simpa [nsmul_eq_mul, Nat.choose_succ_self_right, mul_comm] using
    Ring.choose_smul_choose z (Nat.le_succ k)

private theorem digammaStep (z : ℂ) (hz : 0 < z.re) :
    digamma (z + 1) = digamma z + z⁻¹ := by
  apply digamma_apply_add_one
  intro m h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hre := congrArg re h
  simp only [neg_re, natCast_re] at hre
  linarith

private theorem sevenHalvesNotInteger (m : ℤ) : (7 / 2 : ℂ) ≠ m := by
  intro h
  have hr := congrArg re h
  norm_num at hr
  have hd : (2 : ℝ) * (m : ℝ) = 7 := by linarith
  have hz : (2 : ℤ) * m = 7 := by exact_mod_cast hd
  omega

private noncomputable def signedHarmonicTerm (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * Ring.choose (7 / 2) k * (digamma (9 / 2) - digamma (7 / 2 - k + 1))

private theorem term_zero : signedHarmonicTerm 0 = 0 := by
  simp only [signedHarmonicTerm, Nat.cast_zero, sub_zero]
  rw [show (7 / 2 + 1 : ℂ) = 9 / 2 by norm_num, sub_self, mul_zero]

-- Evaluate the adjacent digamma differences, independently of the power-sum theorem.
private theorem diffs_sevenHalves :
    digamma (9 / 2) - digamma (7 / 2) = (2 / 7 : ℂ) ∧
    digamma (9 / 2) - digamma (5 / 2) = (24 / 35 : ℂ) ∧
    digamma (9 / 2) - digamma (3 / 2) = (142 / 105 : ℂ) ∧
    digamma (9 / 2) - digamma (1 / 2) = (352 / 105 : ℂ) := by
  have h₁ := digammaStep (1 / 2) (by norm_num)
  have h₂ := digammaStep (3 / 2) (by norm_num)
  have h₃ := digammaStep (5 / 2) (by norm_num)
  have h₄ := digammaStep (7 / 2) (by norm_num)
  rw [show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num] at h₁
  rw [show (3 / 2 + 1 : ℂ) = 5 / 2 by norm_num] at h₂
  rw [show (5 / 2 + 1 : ℂ) = 7 / 2 by norm_num] at h₃
  rw [show (7 / 2 + 1 : ℂ) = 9 / 2 by norm_num] at h₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₄]; ring_nf
  · rw [h₄, h₃]; ring_nf
  · rw [h₄, h₃, h₂]; ring_nf
  · rw [h₄, h₃, h₂, h₁]; ring_nf

private theorem term_one : signedHarmonicTerm 1 = -1 := by
  rw [signedHarmonicTerm, show (7 / 2 - (↑(1 : ℕ) : ℂ) + 1) = 7 / 2 by norm_num,
    diffs_sevenHalves.1, Ring.choose_one_right]
  norm_num

private theorem term_two : signedHarmonicTerm 2 = 3 := by
  rw [signedHarmonicTerm, show (7 / 2 - (↑(2 : ℕ) : ℂ) + 1) = 5 / 2 by norm_num,
    diffs_sevenHalves.2.1, chooseStep (7 / 2) 1, Ring.choose_one_right]
  norm_num

private theorem term_three : signedHarmonicTerm 3 = -(71 / 24 : ℂ) := by
  rw [signedHarmonicTerm, show (7 / 2 - (↑(3 : ℕ) : ℂ) + 1) = 3 / 2 by norm_num,
    diffs_sevenHalves.2.2.1, chooseStep (7 / 2) 2, chooseStep (7 / 2) 1, Ring.choose_one_right]
  norm_num

private theorem term_four : signedHarmonicTerm 4 = (11 / 12 : ℂ) := by
  rw [signedHarmonicTerm, show (7 / 2 - (↑(4 : ℕ) : ℂ) + 1) = 1 / 2 by norm_num,
    diffs_sevenHalves.2.2.2, chooseStep (7 / 2) 3, chooseStep (7 / 2) 2, chooseStep (7 / 2) 1,
    Ring.choose_one_right]
  norm_num

private noncomputable def numericMoment (n r : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1), (k : ℂ) ^ r * signedHarmonicTerm k

private theorem origMoment (n r : ℕ) :
    (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose (7 / 2) k *
      (digamma (7 / 2 + 1) - digamma (7 / 2 - k + 1))) = numericMoment n r := by
  apply sum_congr rfl
  intro k _
  rw [signedHarmonicTerm, show (7 / 2 + 1 : ℂ) = 9 / 2 by norm_num]
  ring

private noncomputable def numericCoeff (n j : ℕ) : ℂ :=
  if n < j then 0 else Ring.choose ((n : ℂ) - 7 / 2) (n - j) *
    (digamma (j - 7 / 2 + 1) - digamma (n - 7 / 2 + 1))

-- Two sample sizes distinguish zero extension from the case where A₃ contributes.
private theorem cubic_two : numericMoment 2 3 = 23 := by
  norm_num [numericMoment, sum_range_succ, term_zero, term_one, term_two]

private theorem moments_four : numericMoment 4 0 = -(1 / 24 : ℂ) ∧
    numericMoment 4 1 = -(5 / 24 : ℂ) ∧ numericMoment 4 2 = -(23 / 24 : ℂ) ∧
    numericMoment 4 3 = (43 / 24 : ℂ) := by
  norm_num [numericMoment, sum_range_succ, term_zero, term_one, term_two, term_three, term_four]

example : -6 * numericCoeff 2 3 + 6 * numericCoeff 2 2 - 7 * numericCoeff 2 1 +
    8 * numericCoeff 2 0 = 23 := by
  have h := (sum_choose_harmonic_diff_pow_le_three 2 (7 / 2) sevenHalvesNotInteger).2.2.2
  dsimp only at h
  rw [origMoment] at h
  change numericMoment 2 3 = -6 * numericCoeff 2 3 + 6 * ((2 : ℂ) - 1) * numericCoeff 2 2 -
    (3 * 2 ^ 2 - 3 * 2 + 1) * numericCoeff 2 1 + (2 : ℂ) ^ 3 * numericCoeff 2 0 at h
  norm_num only [show (6 * ((2 : ℂ) - 1)) = 6 by norm_num,
    show (3 * (2 : ℂ) ^ 2 - 3 * 2 + 1) = 7 by norm_num, show (2 : ℂ) ^ 3 = 8 by norm_num] at h
  exact h.symm.trans cubic_two

example : numericCoeff 4 0 = -(1 / 24 : ℂ) ∧
    -numericCoeff 4 1 + 4 * numericCoeff 4 0 = -(5 / 24 : ℂ) ∧
    2 * numericCoeff 4 2 - 7 * numericCoeff 4 1 + 16 * numericCoeff 4 0 = -(23 / 24 : ℂ) ∧
    -6 * numericCoeff 4 3 + 18 * numericCoeff 4 2 - 37 * numericCoeff 4 1 +
      64 * numericCoeff 4 0 = (43 / 24 : ℂ) := by
  have h := sum_choose_harmonic_diff_pow_le_three 4 (7 / 2) sevenHalvesNotInteger
  dsimp only at h
  simp only [origMoment] at h
  change numericMoment 4 0 = numericCoeff 4 0 ∧
    numericMoment 4 1 = -numericCoeff 4 1 + 4 * numericCoeff 4 0 ∧
    numericMoment 4 2 = 2 * numericCoeff 4 2 - (2 * 4 - 1) * numericCoeff 4 1 +
      (4 : ℂ) ^ 2 * numericCoeff 4 0 ∧
    numericMoment 4 3 = -6 * numericCoeff 4 3 + 6 * ((4 : ℂ) - 1) * numericCoeff 4 2 -
      (3 * 4 ^ 2 - 3 * 4 + 1) * numericCoeff 4 1 + (4 : ℂ) ^ 3 * numericCoeff 4 0 at h
  norm_num only [show (2 * 4 - 1 : ℂ) = 7 by norm_num, show (4 : ℂ) ^ 2 = 16 by norm_num,
    show (6 * ((4 : ℂ) - 1)) = 18 by norm_num,
    show (3 * (4 : ℂ) ^ 2 - 3 * 4 + 1) = 37 by norm_num, show (4 : ℂ) ^ 3 = 64 by norm_num] at h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  obtain ⟨v₀, v₁, v₂, v₃⟩ := moments_four
  exact ⟨h₀.symm.trans v₀, h₁.symm.trans v₁, h₂.symm.trans v₂, h₃.symm.trans v₃⟩

-- The independently computed signed coefficients at indices 1, 2 and 3 are
-- -1, 3 and -71/24, so weighting by fourth powers gives -1541/8.
private theorem quartic_three : numericMoment 3 4 = -(1541 / 8 : ℂ) := by
  norm_num [numericMoment, sum_range_succ, term_zero, term_one, term_two, term_three]

attribute [local irreducible] rStirlingSecond

-- The second forward difference of (3 - i)^4 at zero is 81 - 2*16 + 1 = 50.
example : (2 : ℤ) * (rStirlingSecond 5 3 1 : ℤ) = 50 := by
  rw [rStirlingSecond_add_add 4 2 1]
  decide

example : (∑ j ∈ range 4,
    (-1 : ℂ) ^ j * j.factorial * (rStirlingSecond (4 + (3 - j)) 3 (3 - j) : ℂ) *
      Ring.choose ((3 : ℂ) - 7 / 2) (3 - j) *
        (digamma (j - 7 / 2 + 1) - digamma (3 - 7 / 2 + 1))) = -(1541 / 8 : ℂ) := by
  have h := sum_choose_harmonic_diff_rStirling 3 4 (7 / 2) sevenHalvesNotInteger
  rw [origMoment, show min (4 : ℕ) 3 + 1 = 4 by decide] at h
  simpa only [Nat.cast_ofNat] using h.symm.trans quartic_three

-- Two nonzero contributions survive even though the Stirling range extends past n.
example : (2 * (3 : ℚ) + 1) * ((3 : ℕ).centralBinom : ℚ) * ∑ k ∈ range (4 + 1),
    4 ^ k / (2 * k + 1) * k.factorial * (Nat.stirlingSecond 4 k : ℚ) *
      ((3 : ℕ).choose k : ℚ) / (k.centralBinom : ℚ) * (oddHarmonic (3 + 1) - oddHarmonic (k + 1)) =
    544 := by
  refine (sum_four_pow_centralBinom_oddHarmonic_eq_stirling 3 4).symm.trans ?_
  norm_num [sum_range_succ, oddHarmonic, Nat.centralBinom, Nat.choose]

-- Exponent zero includes k = 0 (with 0^0 = 1), not just the positive k terms.
example : (2 * (2 : ℚ) + 1) * ((2 : ℕ).centralBinom : ℚ) * ∑ k ∈ range (0 + 1),
    4 ^ k / (2 * k + 1) * k.factorial * (Nat.stirlingSecond 0 k : ℚ) *
      ((2 : ℕ).choose k : ℚ) / (k.centralBinom : ℚ) * (oddHarmonic (2 + 1) - oddHarmonic (k + 1)) =
    16 := by
  refine (sum_four_pow_centralBinom_oddHarmonic_eq_stirling 2 0).symm.trans ?_
  norm_num [sum_range_succ, oddHarmonic, Nat.centralBinom, Nat.choose]

example (r : ℕ) : ∑ k ∈ range (r + 1),
    4 ^ k / (2 * k + 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
      ((0 : ℕ).choose k : ℚ) / (k.centralBinom : ℚ) * (oddHarmonic 1 - oddHarmonic (k + 1)) =
    0 := by
  simpa [sum_range_succ] using (sum_four_pow_centralBinom_oddHarmonic_eq_stirling 0 r).symm

-- Evaluate the weighted sum independently: the terms at k = 1, 2, 3 are 1/2, 2, 69/16.
example : 1 / 4 ^ (3 : ℕ) * ∑ k ∈ range (min 2 3 + 1),
    (-1 : ℚ) ^ k * k.factorial * (rStirlingSecond (2 + (3 - k)) 3 (3 - k) : ℚ) * 4 ^ k *
      ((7 : ℕ).choose (2 * k + 1) : ℚ) * ((3 - k).centralBinom : ℚ) /
        ((3 : ℕ).choose k : ℚ) * (oddHarmonic 4 - oddHarmonic (k + 1)) = 109 / 16 := by
  refine (centralBinomPowSum_oddHarmonic_eq_rStirling 3 2).1.symm.trans ?_
  norm_num [centralBinomPowSum, sum_range_succ, oddHarmonic, Nat.centralBinom, Nat.choose]

-- The cutoff is min r n even when the exponent exceeds the upper limit of the sum.
example : 1 / 4 ^ (2 : ℕ) * ∑ k ∈ range (min 4 2 + 1),
    (-1 : ℚ) ^ k * k.factorial * (rStirlingSecond (4 + (2 - k)) 2 (2 - k) : ℚ) * 4 ^ k *
      ((5 : ℕ).choose (2 * k + 1) : ℚ) * ((2 - k).centralBinom : ℚ) /
        ((2 : ℕ).choose k : ℚ) * (oddHarmonic 3 - oddHarmonic (k + 1)) = 17 / 2 := by
  refine (centralBinomPowSum_oddHarmonic_eq_rStirling 2 4).1.symm.trans ?_
  norm_num [centralBinomPowSum, sum_range_succ, oddHarmonic, Nat.centralBinom, Nat.choose]

example : (2 * (2 : ℚ) + 1) * ((2 : ℕ).centralBinom : ℚ) / 4 ^ (2 : ℕ) *
    (oddHarmonic 3 - 1) = 1 := by
  refine (centralBinomPowSum_oddHarmonic_eq_rStirling 2 0).2.1.symm.trans ?_
  norm_num [centralBinomPowSum, sum_range_succ, oddHarmonic, Nat.centralBinom, Nat.choose]

example : (3 : ℚ) * (2 * 3 + 1) / 3 * ((3 : ℕ).centralBinom : ℚ) / 4 ^ (3 : ℕ) *
    (oddHarmonic 4 - 1 / 3) = 47 / 16 := by
  refine (centralBinomPowSum_oddHarmonic_eq_rStirling 3 1).2.2.symm.trans ?_
  norm_num [centralBinomPowSum, sum_range_succ, oddHarmonic, Nat.centralBinom, Nat.choose]

example (r : ℕ) : centralBinomPowSum oddHarmonic r 0 = 0 := by
  rw [(centralBinomPowSum_oddHarmonic_eq_rStirling 0 r).1]
  simp

private def inverseOddHarmonicRhs (n r : ℕ) : ℚ :=
  1 / ((2 * n + 1) * (n.centralBinom : ℚ)) * ∑ k ∈ range (min r n + 1),
    (-1) ^ k * k.factorial * (Nat.stirlingSecond r k : ℚ) * 4 ^ k *
      ((n - k).centralBinom : ℚ) * oddHarmonic (n - k)

-- At n = 2 and r = 3, only the term k = 1 survives on the left.
example : inverseOddHarmonicRhs 2 3 = -(4 / 15) := by
  unfold inverseOddHarmonicRhs
  refine (sum_alternating_inv_centralBinom_oddHarmonic_eq_stirling 2 3).symm.trans ?_
  norm_num [sum_range_succ, oddHarmonic, Nat.centralBinom, Nat.choose]

-- At n = 0 the only odd-harmonic difference is zero, for every exponent.
example (r : ℕ) : inverseOddHarmonicRhs 0 r = 0 := by
  rw [inverseOddHarmonicRhs, ← sum_alternating_inv_centralBinom_oddHarmonic_eq_stirling 0 r]
  simp

private def oddHarmonicDifferenceLhs (n r : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℚ) * 4 ^ k / (k.centralBinom : ℚ) *
    (k : ℚ) ^ r * (oddHarmonic n - oddHarmonic k)

-- The would-be k = n term has a nonzero Stirling coefficient at n = r = 2.
example : oddHarmonicDifferenceLhs 2 2 = -(4 / 3) := by
  rw [oddHarmonicDifferenceLhs, sum_alternating_inv_centralBinom_oddHarmonic_sub_eq_stirling]
  norm_num [sum_range_succ, oddHarmonic, Nat.stirlingSecond, Nat.centralBinom, Nat.choose]

-- The k = 0 term survives at exponent zero.
example : oddHarmonicDifferenceLhs 1 0 = 1 := by
  rw [oddHarmonicDifferenceLhs, sum_alternating_inv_centralBinom_oddHarmonic_sub_eq_stirling]
  norm_num [sum_range_succ, oddHarmonic, Nat.stirlingSecond, Nat.centralBinom, Nat.choose]

example (r : ℕ) : oddHarmonicDifferenceLhs 0 r = 0 := by
  rw [oddHarmonicDifferenceLhs, sum_alternating_inv_centralBinom_oddHarmonic_sub_eq_stirling]
  simp
