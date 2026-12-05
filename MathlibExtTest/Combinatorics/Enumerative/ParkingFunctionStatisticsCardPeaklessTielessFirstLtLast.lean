/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessTielessFirstLtLast
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessTielessFirstLtLast` -/

namespace MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessTielessFirstLtLast

open MetaMathlibExt

set_option quotPrecheck false in
/-- `w` has no ties. -/
local notation "NoTies" w:max => ∀ i j, j.val = i.val + 1 → w i ≠ w j

set_option quotPrecheck false in
/-- `w` has no peaks. -/
local notation "NoPeaks" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w i < w j ∧ w k < w j)

set_option quotPrecheck false in
/-- The peakless-tieless parking functions `PTPF_n`. -/
local notation "ptpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoPeaks f)
    Finset.univ

set_option quotPrecheck false in
/-- Number of `α ∈ PTPF_m` whose first and last entries satisfy `r`. -/
local notation "ptpfEnds" m:max r:max =>
  ((ptpfSet m).filter (fun f => ∃ i j : Fin m, i.val = 0 ∧ j.val + 1 = m ∧ r (f i) (f j))).card

-- Length two: the count is `F 2 = 1`.
example : ((ptpfEnds (1 + 1) (fun a b : Fin (1 + 1) => a < b) : ℕ) : ℚ) = 1 := by
  rw [card_peakless_tieless_first_lt_last]
  norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]

-- Length three: the count is `F 3 = 2`.
example : ((ptpfEnds (2 + 1) (fun a b : Fin (2 + 1) => a < b) : ℕ) : ℚ) = 2 := by
  rw [card_peakless_tieless_first_lt_last]
  norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]

-- The length-three count as a natural-number equation.
example : ptpfEnds (2 + 1) (fun a b : Fin (2 + 1) => a < b) = 2 := by
  have h := card_peakless_tieless_first_lt_last 2
  norm_num [fineNumber, Finset.sum_range_succ, Nat.choose] at h
  exact_mod_cast h

end MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessTielessFirstLtLast
