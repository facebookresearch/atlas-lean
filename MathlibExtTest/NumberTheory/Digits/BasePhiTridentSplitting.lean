/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BergmanLucasEvenAdd
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiTridentSplitting

open MetaMathlibExt

private theorem trident_values :
    basePhiValue ({1, -2} : Finset ℤ) = (2 : ℝ) ∧
    basePhiValue ({2, -2} : Finset ℤ) = (3 : ℝ) ∧
    basePhiValue ({2, 0, -2} : Finset ℤ) = (4 : ℝ) := by
  have h₂ := basePhiValue_one_neg_two
  rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_singleton, zpow_one] at h₂
  have hrec : φ + 1 = φ ^ (2 : ℤ) := by
    simpa only [show (1 : ℤ) - 1 = 0 by decide, show (1 : ℤ) + 1 = 2 by decide,
      zpow_zero, zpow_one] using BasePhiRepresentations.pow_add_prev 1
  refine ⟨basePhiValue_one_neg_two, ?_, ?_⟩
  · rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith
  · rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, zpow_zero]
    linarith

private theorem middle_lucas_value : lucasNumber 2 = 3 := by
  have h := trident_values.2.1
  rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hpair := BasePhiLucasPowers.pair_value 1
  norm_num only [Nat.mul_one, Int.cast_ofNat, mul_one] at hpair
  exact_mod_cast hpair.symm.trans h

-- The canonical expansions of 2, 3 and 4 all have just position -2 below the radix point.
example : ({1, -2} : Finset ℤ).filter (· < 0) = {-2} ∧
    ({2, -2} : Finset ℤ).filter (· < 0) = {-2} ∧
    ({2, 0, -2} : Finset ℤ).filter (· < 0) = {-2} := by
  decide

private theorem expansion_two : IsBasePhiExpansion 2 {1, -2} :=
  (IsBasePhiExpansion.iff_eq_of_bergman_value isBergmanExpansion_one_neg_two
    (by exact_mod_cast trident_values.1)).mpr rfl

private theorem expansion_three : IsBasePhiExpansion 3 {2, -2} :=
  (IsBasePhiExpansion.iff_eq_of_bergman_value (isBergmanExpansion_iff.mpr (by decide))
    (by exact_mod_cast trident_values.2.1)).mpr rfl

private theorem expansion_four : IsBasePhiExpansion 4 {2, 0, -2} :=
  (IsBasePhiExpansion.iff_eq_of_bergman_value (isBergmanExpansion_iff.mpr (by decide))
    (by exact_mod_cast trident_values.2.2)).mpr rfl

example : ({1, -2} : Finset ℤ).filter (· < 0) = ({2, -2} : Finset ℤ).filter (· < 0) ∧
    ({2, -2} : Finset ℤ).filter (· < 0) = ({2, 0, -2} : Finset ℤ).filter (· < 0) := by
  refine basePhi_trident_splitting 1 le_rfl {1, -2} {2, -2} {2, 0, -2} ?_ ?_ ?_
  · simpa only [Nat.mul_one, middle_lucas_value] using expansion_two
  · simpa only [Nat.mul_one, middle_lucas_value] using expansion_three
  · simpa only [Nat.mul_one, middle_lucas_value] using expansion_four

end MathlibExtTest.NumberTheory.Digits.BasePhiTridentSplitting
