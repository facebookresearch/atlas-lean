/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedTauTwoMulPrime

open MetaMathlibExt PowerSeries
open scoped Finset

-- At degree zero the only pair is `(0, 0)`. This also checks the index shift.
example : generalizedTau 6 1 ≡
    (∑ r ∈ Finset.Icc (0 : ℤ) 0, ∑ s ∈ Finset.Icc (0 : ℤ) 0,
      if 0 = 3 * (pentagonal r + pentagonal s) then ((r + s).negOnePow : ℤ) else 0) [ZMOD 3] := by
  simp [generalizedTau_one, pentagonal_def]

-- In `(1 - X - X² + O(X⁴))⁶`, the coefficient of `X³` is `6 * 5 - choose(6, 3) = 10`.
private theorem tau_six_four : generalizedTau 6 4 = 10 := by
  let E := pentagonalSeries ℤ
  have h0 : coeff 0 E = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries_int]
  have h1 : coeff 1 E = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal (R := ℤ) 1
  have h2 : coeff 2 E = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal (R := ℤ) (-1)
  have h3 : coeff 3 E = 0 := by
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨r, hr⟩
    have h := two_mul_natCast_pentagonal r
    norm_num [hr] at h
    have hlo : -1 ≤ r := by
      by_contra! hn
      have hneg : r ≤ -2 := by omega
      nlinarith only [h, hneg, mul_nonneg (show 0 ≤ -r by omega) (show 0 ≤ -r - 2 by omega)]
    have hhi : r ≤ 1 := by
      by_contra! hn
      have hpos : 2 ≤ r := by omega
      nlinarith only [h, hpos, mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r - 2 by omega)]
    interval_cases r <;> norm_num [pentagonal_def] at hr
  rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, generalizedTau_natCast,
    show 4 = 3 + 1 by rfl, coeff_succ_X_mul]
  change coeff 3 (E ^ 6) = 10
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    coeff_one, h0, h1, h2, h3]

-- The ordered pairs `(0, 1)` and `(1, 0)` each contribute `-1`.
private theorem pentagonal_sum_three :
    (∑ r ∈ Finset.Icc (-3 : ℤ) 3, ∑ s ∈ Finset.Icc (-3 : ℤ) 3,
      if 3 = 3 * (pentagonal r + pentagonal s) then ((r + s).negOnePow : ℤ) else 0) = -2 := by
  simp only [Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
  decide

-- Compute both sides independently of the theorem under test.
example : generalizedTau 6 4 ≡
    (∑ r ∈ Finset.Icc (-3 : ℤ) 3, ∑ s ∈ Finset.Icc (-3 : ℤ) 3,
      if 3 = 3 * (pentagonal r + pentagonal s) then ((r + s).negOnePow : ℤ) else 0) [ZMOD 3] := by
  rw [tau_six_four, pentagonal_sum_three]
  decide

example : generalizedTau 6 4 ≡ -2 [ZMOD 3] := by
  rw [← pentagonal_sum_three]
  exact generalizedTau_two_mul_prime_succ_modEq 3 Nat.prime_three (by decide) 3
