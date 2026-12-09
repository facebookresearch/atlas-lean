/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitionsFourRepetitionsComplete

open PowerSeries MetaMathlibExt

namespace FrobeniusPartitionsFourRepetitionsCompleteTest

/-- Positive test for `frobeniusPartitionRepCount_four_zero_one` (both values nonzero). -/
example : frobeniusPartitionRepCount 4 0 = 1 ∧ frobeniusPartitionRepCount 4 1 = 1 :=
  frobeniusPartitionRepCount_four_zero_one

/-- Positive nonzero test for `frobeniusPartitionRepCount_four_ten_mul_add_six_mod_five` at
nonzero `n = 1` (`φ₄(16) ≡ 0 [MOD 5]`) and `n = 2` (`φ₄(26) ≡ 0 [MOD 5]`). -/
example :
    frobeniusPartitionRepCount 4 (10 * 1 + 6) ≡ 0 [MOD 5] ∧
    frobeniusPartitionRepCount 4 (10 * 2 + 6) ≡ 0 [MOD 5] :=
  ⟨frobeniusPartitionRepCount_four_ten_mul_add_six_mod_five 1,
   frobeniusPartitionRepCount_four_ten_mul_add_six_mod_five 2⟩

/-- Positive nonzero test for `frobeniusPartitionRepCount_four_ten_mul_add_one_mod_five`:
- `n = 0` (`k = 0`): `φ₄(1) = 1 ≡ 1 [ZMOD 5]`,
- `n = 1` (no `k` with `1 = k(3k+1)`): `φ₄(11) ≡ 0 [MOD 5]`,
- `n = 2` (`k = -1`): `φ₄(21) ≡ 0 [ZMOD 5]`,
- `n = 4` (`k = 1`): `φ₄(41) ≡ 2 [ZMOD 5]`. -/
example :
    ((frobeniusPartitionRepCount 4 (10 * 0 + 1) : ℤ) ≡ 1 [ZMOD 5]) ∧
    (frobeniusPartitionRepCount 4 (10 * 1 + 1) ≡ 0 [MOD 5]) ∧
    ((frobeniusPartitionRepCount 4 (10 * 2 + 1) : ℤ) ≡ 0 [ZMOD 5]) ∧
    ((frobeniusPartitionRepCount 4 (10 * 4 + 1) : ℤ) ≡ 2 [ZMOD 5]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := (frobeniusPartitionRepCount_four_ten_mul_add_one_mod_five 0).1 0 (by norm_num)
    rwa [zero_add] at h0
  · apply (frobeniusPartitionRepCount_four_ten_mul_add_one_mod_five 1).2
    rintro ⟨k, hk⟩
    have hk' : (1 : ℤ) = k * (3 * k + 1) := by exact_mod_cast hk
    have : k = 0 ∨ k ≥ 1 ∨ k ≤ -1 := by omega
    rcases this with rfl | h | h <;> nlinarith
  · have h2 := (frobeniusPartitionRepCount_four_ten_mul_add_one_mod_five 2).1 (-1) (by norm_num)
    rwa [neg_add_cancel] at h2
  · have h4 := (frobeniusPartitionRepCount_four_ten_mul_add_one_mod_five 4).1 1 (by norm_num)
    rwa [show (1 : ℤ) + 1 = 2 by norm_num] at h4

/-- Positive nonzero test for `frobeniusPartitionRepCount_four_two_dissection` checking both
2-dissection identities and verifying their nonzero constant term `1`. -/
example :
    (qEulerProduct 1 ^ 12 * qEulerProduct 4 ^ 4 * qEulerProduct 5 * qEulerProduct 10 ^ 2 *
        PowerSeries.mk (fun n => (frobeniusPartitionRepCount 4 (2 * n) : ℤ))).coeff 0 =
      (qEulerProduct 1 ^ 3 * qEulerProduct 2 ^ 10 * qEulerProduct 4 ^ 2 * qEulerProduct 5 ^ 2 *
          qEulerProduct 10 +
        2 * X * qEulerProduct 2 ^ 15 * qEulerProduct 5 * qEulerProduct 20 ^ 2 -
        8 * X * qEulerProduct 1 ^ 5 * qEulerProduct 4 ^ 10 * qEulerProduct 10 ^ 3).coeff 0 ∧
    (qEulerProduct 1 ^ 6 * qEulerProduct 4 ^ 2 * qEulerProduct 5 ^ 2 *
        PowerSeries.mk (fun n => (frobeniusPartitionRepCount 4 (2 * n + 1) : ℤ))).coeff 0 =
      (qEulerProduct 2 ^ 7 * qEulerProduct 10 ^ 2).coeff 0 ∧
    (qEulerProduct 2 ^ 7 * qEulerProduct 10 ^ 2).coeff 0 = 1 := by
  have h := frobeniusPartitionRepCount_four_two_dissection
  refine ⟨congrArg (PowerSeries.coeff 0) h.1, congrArg (PowerSeries.coeff 0) h.2, ?_⟩
  have h0 : (0 : ℕ) = pentagonal 0 := by
    have h2 := two_mul_natCast_pentagonal 0
    omega
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
    qEulerProduct_eq_expand 2 (by decide), qEulerProduct_eq_expand 10 (by decide),
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    ← PowerSeries.coeff_zero_eq_constantCoeff, h0, PowerSeries.coeff_pentagonalSeries_pentagonal]
  norm_num

/-- Negative boundary test for `frobeniusPartitionRepCount_four_ten_mul_add_six_mod_five`:
shifting the residue from `10n + 6` to `10n + 2` breaks divisibility by `5`
(`φ₄(2) = 3 ≢ 0 [MOD 5]`). -/
example : ¬ (frobeniusPartitionRepCount 4 (10 * 0 + 2) ≡ 0 [MOD 5]) := by
  decide +kernel

/-- Negative boundary test for `frobeniusPartitionRepCount_four_ten_mul_add_one_mod_five`:
when `n = 0 = 0 * (3 * 0 + 1)` violates the hypothesis `¬ ∃ k, n = k(3k+1)`, the congruence
`φ₄(10n + 1) ≡ 0 [MOD 5]` genuinely fails (`φ₄(1) = 1 ≢ 0 [MOD 5]`). -/
example : ¬ (frobeniusPartitionRepCount 4 (10 * 0 + 1) ≡ 0 [MOD 5]) := by
  decide +kernel

end FrobeniusPartitionsFourRepetitionsCompleteTest
