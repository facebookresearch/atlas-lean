/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.RamanujanTauModSeven

open MetaMathlibExt PowerSeries

-- The first coefficient of Euler's product is -1 and its constant coefficient is 1.
example : generalizedTau 24 2 = -24 := by
  have hE : coeff 1 (pentagonalSeries ℤ) = -1 := by
    have h := coeff_pentagonalSeries_pentagonal (R := ℤ) 1
    have hidx : pentagonal 1 = 1 := by norm_num [pentagonal_def]
    rw [hidx] at h
    simpa using h
  have hpow (k : ℕ) : coeff 1 (pentagonalSeries ℤ ^ k) = -(k : ℤ) := by
    induction k with
    | zero => simp [coeff_one]
    | succ k ih =>
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_pentagonalSeries_int, hE, ih, add_comm]
  rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast, coeff_succ_X_mul]
  exact hpow 24

-- The only contributing pair at n = 1 is (m, r) = (1, 0).
private theorem triangular_sum_one :
    (∑ m ∈ Finset.range 2, ∑ r ∈ Finset.range 2,
      if m * (m + 1) / 2 + 7 * (r * (r + 1) / 2) = 1 then
        (-1 : ℤ) ^ (m + r) * ((2 * m + 1 : ℕ) : ℤ) * ((2 * r + 1 : ℕ) : ℤ)
      else 0) = -3 := by
  norm_num [Finset.sum_range_succ]

example : generalizedTau 24 2 ≡ -3 [ZMOD 7] := by
  have h := ramanujanTau_succ_modEq_triangular_sum_seven 1 (by decide)
  rw [show (1 + 1 : ℕ) = 2 by rfl, triangular_sum_one] at h
  exact h

-- At the first positive multiple, the progression gives integer divisibility.
example : (7 : ℤ) ∣ generalizedTau 24 7 :=
  Int.modEq_zero_iff_dvd.mp (ramanujanTau_seven_mul_modEq_zero 1 one_pos)

-- The congruence is not true at every positive index: τ(2) is -3 modulo seven.
example : ¬ (7 : ℤ) ∣ generalizedTau 24 2 := by
  have h := ramanujanTau_succ_modEq_triangular_sum_seven 1 (by decide)
  rw [triangular_sum_one] at h
  intro hd
  exact (by decide : ¬((-3 : ℤ) ≡ 0 [ZMOD 7])) (h.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
