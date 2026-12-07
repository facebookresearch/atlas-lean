/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoThreeDissection
import Mathlib.Tactic.NormNum

/-!
# Positive-degree checks for the 2-regular tripartition 3-dissection

The coefficient of degree one in each residue identity gives the tripartition counts
at sizes three, four and five.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 7, eqs. (10)–(12)
(`integers-2024-A86-lem-7`).
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoThreeDissection

private theorem coeff_euler_linear (k : ℕ) (hk : 1 ≤ k) :
    coeff 1 (qEulerProduct k) = if k = 1 then -1 else 0 := by
  by_cases h : k = 1
  · simp [h, qEulerProduct_one, coeff_pentagonalSeries_one]
  · rw [qEulerProduct_eq_expand k (by omega),
      coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))]
    simp [h]

example : regularTripartitionCount 2 3 = 13 := by
  have h := congrArg (coeff 1) regularTripartitionCount_two_three_dissection.1
  norm_num [coeff_one_mul, coeff_one_pow, coeff_euler_linear,
    coeff_zero_eq_constantCoeff, regularTripartitionCount_zero,
    coeff_mk, constantCoeff_qEulerProduct] at h
  omega

example : regularTripartitionCount 2 4 = 24 := by
  have h := congrArg (coeff 1) regularTripartitionCount_two_three_dissection.2.1
  norm_num [coeff_one_mul, coeff_one_pow, coeff_euler_linear,
    coeff_zero_eq_constantCoeff, regularTripartitionCount_one,
    coeff_mk, constantCoeff_qEulerProduct] at h
  omega

example : regularTripartitionCount 2 5 = 42 := by
  have h₀ := congrArg constantCoeff regularTripartitionCount_two_three_dissection.2.2
  have h := congrArg (coeff 1) regularTripartitionCount_two_three_dissection.2.2
  norm_num [coeff_one_mul, coeff_one_pow, coeff_euler_linear,
    coeff_zero_eq_constantCoeff, coeff_mk, constantCoeff_qEulerProduct, map_ofNat] at h₀ h
  omega

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoThreeDissection
