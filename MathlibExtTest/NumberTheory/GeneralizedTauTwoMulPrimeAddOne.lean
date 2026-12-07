/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauTwoMulPrimeAddOne
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand

open MetaMathlibExt PowerSeries
open scoped Finset

-- At degree zero, the only triple is (0, 0, 0) and the tau coefficient is 1.
example : generalizedTau 7 1 ≡
    ∑ r ∈ Finset.Icc (0 : ℤ) 0, ∑ s ∈ Finset.Icc (0 : ℤ) 0, ∑ t ∈ Finset.Icc (0 : ℤ) 0,
      if 0 = pentagonal r + 3 * (pentagonal s + pentagonal t) then
        ((r + s + t).negOnePow : ℤ) else 0 [ZMOD 3] := by
  simp [generalizedTau_one, pentagonal_def]

-- The degree-three coefficient of (1 - X - X² + O(X⁴))⁷ is 7·6 − choose(7,3) = 7.
private theorem tau_seven_four : generalizedTau 7 4 = 7 := by
  let E := pentagonalSeries ℤ
  have h0 : coeff 0 E = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]
  have h1 : coeff 1 E = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal (R := ℤ) 1
  have h2 : coeff 2 E = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal (R := ℤ) (-1)
  have h3 : coeff 3 E = 0 := by
    dsimp [E]
    rw [← expand_one_apply (pentagonalSeries ℤ), coeff_expand_pentagonalSeries _ _ le_rfl]
    simp only [Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
    decide
  rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, generalizedTau_natCast,
    show 4 = 3 + 1 by rfl, coeff_succ_X_mul]
  change coeff 3 (E ^ 7) = 7
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    coeff_one, h0, h1, h2, h3]

private theorem pentagonal_sum_three :
    (∑ r ∈ Finset.Icc (-3 : ℤ) 3, ∑ s ∈ Finset.Icc (-3 : ℤ) 3, ∑ t ∈ Finset.Icc (-3 : ℤ) 3,
      if 3 = pentagonal r + 3 * (pentagonal s + pentagonal t) then
        ((r + s + t).negOnePow : ℤ) else 0) = -2 := by
  -- Only (0, 1, 0) and (0, 0, 1) contribute.
  simp only [Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
  decide

-- Compute both sides without invoking the new congruence.
example : generalizedTau 7 4 ≡
    (∑ r ∈ Finset.Icc (-3 : ℤ) 3, ∑ s ∈ Finset.Icc (-3 : ℤ) 3, ∑ t ∈ Finset.Icc (-3 : ℤ) 3,
      if 3 = pentagonal r + 3 * (pentagonal s + pentagonal t) then
        ((r + s + t).negOnePow : ℤ) else 0) [ZMOD 3] := by
  rw [tau_seven_four, pentagonal_sum_three]
  decide

-- Client use of the public theorem, with both dilated positions contributing.
example : generalizedTau 7 4 ≡ -2 [ZMOD 3] := by
  rw [← pentagonal_sum_three]
  exact generalizedTau_two_mul_prime_add_one_succ_modEq 3 Nat.prime_three (by decide) 3
