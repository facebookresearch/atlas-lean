/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import Mathlib.Tactic.NormNum

open MetaMathlibExt QPochhammer

-- Check the public statement at a nonzero argument inside the unit disk.
example :
    let E : ℕ → ℂ := fun k => if hk : k = 0 then 1 else
      qPochhammerInf ((1 / 2 : ℂ) ^ k) ((1 / 2 : ℂ) ^ k)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by norm_num) hk)
    E 1 / E 2 ^ 2 =
      E 3 ^ 2 * E 9 ^ 3 / E 6 ^ 6 - (1 / 2 : ℂ) * (E 3 ^ 3 * E 18 ^ 3 / E 6 ^ 7) +
        (1 / 2 : ℂ) ^ 2 * (E 3 ^ 4 * E 18 ^ 6 / (E 6 ^ 8 * E 9 ^ 3)) :=
  eulerFunction_one_div_two_sq_eq (1 / 2) (by norm_num)

-- At zero the correction terms vanish and the leading Euler quotient equals one.
example : qPochhammerInf 0 0 (by simp) / qPochhammerInf 0 0 (by simp) ^ 2 = 1 := by
  have h := eulerFunction_one_div_two_sq_eq 0 (by simp)
  norm_num [qPochhammerInf_zero_left] at h ⊢

-- At q = 0 all Euler factors are one. Check the leading and subtracted terms separately.
example :
    let f (k : ℕ) := qPochhammerInfRaw ((0 : ℂ) ^ k) ((0 : ℂ) ^ k)
    f 1 * f 4 / f 2 = 1 ∧
      f 3 * f 12 * f 18 ^ 5 / (f 6 ^ 2 * f 9 ^ 2 * f 36 ^ 2) = 1 ∧
      (0 : ℂ) * f 9 * f 36 / f 18 = 0 := by
  have h : qPochhammerInfRaw 0 0 = 1 := by
    rw [qPochhammerInfRaw_eq_tprod]
    simp
  dsimp only
  norm_num [h]

-- A client at a nonzero argument, where the second term enters with a minus sign.
example :
    let q : ℂ := 1 / 2
    let f (k : ℕ) := qPochhammerInfRaw (q ^ k) (q ^ k)
    f 1 * f 4 / f 2 = f 3 * f 12 * f 18 ^ 5 / (f 6 ^ 2 * f 9 ^ 2 * f 36 ^ 2) -
      q * f 9 * f 36 / f 18 := by
  simpa only [pow_one] using ramanujanPsi_neg_dissection (1 / 2) (by norm_num)
