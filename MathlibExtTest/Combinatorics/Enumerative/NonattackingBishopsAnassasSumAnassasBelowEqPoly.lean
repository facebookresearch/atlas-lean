/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEqPoly
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEq

/-!
# Tests for the polynomial formula for nonattacking anassas

Concrete two-anassa, one-anassa, and over-capacity cases of Santos's polynomial formula.
Each test evaluates the count through the total-count formula, then transfers it across
the polynomial formula.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEqPoly

open Finset MetaMathlibExt

example : (∑ d ∈ range (2 * 2 + 1),
    (∑ i ∈ Icc d (2 * 2), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
      ∑ j ∈ range (min ((2 + 1) / 2) (2 * 2 - i) + 1),
        (2 : ℚ) ^ ((2 : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((2 - j).choose (j - 1) : ℚ)) + ((2 - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) *
          ∑ p ∈ Icc (i - 2) (2 - j), (twoAssocStirlingSecond (p + 2 - j) p : ℚ) *
            ∑ b ∈ range (j + 1),
              (p.choose b : ℚ) * ((2).choose (j - b) : ℚ) * (b.choose (2 + p - i) : ℚ)) *
      (3 : ℚ) ^ d) = 22 := by
  have h : (∑ p ∈ range (2 + 1), (anassasBelow 3 2 p : ℚ)) = 22 := by
    rw [sum_anassasBelow_eq]
    norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]
  have hT := sum_anassasBelow_eq_poly 3 2
  rw [h] at hT
  exact hT.symm

example : (∑ d ∈ range (2 * 2 + 1),
    (∑ i ∈ Icc d (2 * 2), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
      ∑ j ∈ range (min ((2 + 1) / 2) (2 * 2 - i) + 1),
        (2 : ℚ) ^ ((2 : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((2 - j).choose (j - 1) : ℚ)) + ((2 - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) *
          ∑ p ∈ Icc (i - 2) (2 - j), (twoAssocStirlingSecond (p + 2 - j) p : ℚ) *
            ∑ b ∈ range (j + 1),
              (p.choose b : ℚ) * ((2).choose (j - b) : ℚ) * (b.choose (2 + p - i) : ℚ)) *
      (2 : ℚ) ^ d) = 3 := by
  have h : (∑ p ∈ range (2 + 1), (anassasBelow 2 2 p : ℚ)) = 3 := by
    rw [sum_anassasBelow_eq]
    norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]
  have hT := sum_anassasBelow_eq_poly 2 2
  rw [h] at hT
  exact hT.symm

example : (∑ d ∈ range (2 * 1 + 1),
    (∑ i ∈ Icc d (2 * 1), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
      ∑ j ∈ range (min ((1 + 1) / 2) (2 * 1 - i) + 1),
        (2 : ℚ) ^ ((1 : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((1 - j).choose (j - 1) : ℚ)) + ((1 - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) *
          ∑ p ∈ Icc (i - 1) (1 - j), (twoAssocStirlingSecond (p + 1 - j) p : ℚ) *
            ∑ b ∈ range (j + 1),
              (p.choose b : ℚ) * ((1).choose (j - b) : ℚ) * (b.choose (1 + p - i) : ℚ)) *
      (4 : ℚ) ^ d) = 16 := by
  have h : (∑ p ∈ range (1 + 1), (anassasBelow 4 1 p : ℚ)) = 16 := by
    rw [sum_anassasBelow_eq]
    norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]
  have hT := sum_anassasBelow_eq_poly 4 1
  rw [h] at hT
  exact hT.symm

example : (∑ d ∈ range (2 * 3 + 1),
    (∑ i ∈ Icc d (2 * 3), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
      ∑ j ∈ range (min ((3 + 1) / 2) (2 * 3 - i) + 1),
        (2 : ℚ) ^ ((3 : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((3 - j).choose (j - 1) : ℚ)) + ((3 - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) *
          ∑ p ∈ Icc (i - 3) (3 - j), (twoAssocStirlingSecond (p + 3 - j) p : ℚ) *
            ∑ b ∈ range (j + 1),
              (p.choose b : ℚ) * ((3).choose (j - b) : ℚ) * (b.choose (3 + p - i) : ℚ)) *
      (2 : ℚ) ^ d) = 0 := by
  have h : (∑ p ∈ range (3 + 1), (anassasBelow 2 3 p : ℚ)) = 0 := by
    rw [sum_anassasBelow_eq]
    norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]
  have hT := sum_anassasBelow_eq_poly 2 3
  rw [h] at hT
  exact hT.symm

end MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEqPoly
