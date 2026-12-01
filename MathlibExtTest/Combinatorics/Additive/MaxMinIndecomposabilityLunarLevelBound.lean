/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound
import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Level-count regressions for nonextremal lunar products -/

namespace MathlibExtTest.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound

open MetaMathlibExt

private def oneDigit : Fin 1 → Fin 2 := fun _ => 1

private theorem oneDigit_mul : maxMinMul (digitSeq oneDigit) (digitSeq oneDigit) =
    digitSeq oneDigit :=
  (maxMinMul_digitSeq_singleton_eq_iff _ _ _).mpr (by decide)

private theorem oneDigit_count : lunarLevelCount 1 oneDigit = 1 := by
  rw [lunarLevelCount_singleton]
  decide

-- At level 1 the product center is 0 and the factor center is 1/2. Each
-- factorization has counts 1 and 1, so the larger deviation is 3/2.
private theorem oneDigit_nonextremal_iff (d : ℝ) :
    oneDigit ∉ lunarHoeffdingExtremalSet 2 0 d ↔ 3 ≤ d := by
  constructor
  · intro hd
    have hdev := (not_mem_lunarHoeffdingExtremalSet_iff.mp hd 1 (by decide) (by decide)).2
      oneDigit oneDigit oneDigit_mul
    norm_num [oneDigit_count] at hdev
    linarith
  · intro hd
    apply not_mem_lunarHoeffdingExtremalSet_iff.mpr
    intro i hi hib
    have hi1 : i = 1 := by omega
    subst i
    constructor
    · norm_num [oneDigit_count]
      linarith
    · intro f g hfg
      have hmin : min (f 0 : ℕ) (g 0 : ℕ) = 1 :=
        (maxMinMul_digitSeq_singleton_eq_iff f g oneDigit).mp hfg
      obtain ⟨hf, hg⟩ := le_min_iff.mp hmin.ge
      simp [lunarLevelCount_singleton, hf, hg]
      norm_num
      linarith

-- Compute the bound independently at the exact nonextremality threshold.
example : oneDigit ∉ lunarHoeffdingExtremalSet 2 0 3 ∧
    (lunarLevelCount 1 oneDigit : ℝ) ≤
      lunarLevelCount 1 oneDigit + lunarLevelCount 1 oneDigit + 3 := by
  exact ⟨(oneDigit_nonextremal_iff 3).mpr le_rfl, by norm_num [oneDigit_count]⟩

example : (lunarLevelCount 1 oneDigit : ℝ) ≤
    lunarLevelCount 1 oneDigit + lunarLevelCount 1 oneDigit + 3 :=
  lunarLevelCount_le_of_not_mem_lunarHoeffdingExtremalSet oneDigit_mul
    ((oneDigit_nonextremal_iff 3).mpr le_rfl) (by decide) (by decide)

private def lowerFactorLeft : Finset (Fin 10) := {0, 1}
private def lowerFactorRight : Finset (Fin 10) := {0, 2}
private def lowerProduct : Finset (Fin 10) := {0, 1, 2, 3}

private def binaryWord (s : Finset (Fin 10)) (i : Fin 10) : Fin 2 :=
  if i ∈ s then 1 else 0

-- This concrete product stays within half a digit of its center, but the factors fall below
-- their center by a full digit. Use the public support formulas, not the bound under test.
example :
    |(lunarLevelCount 1 (binaryWord lowerProduct) : ℝ) - 9 / 2| = 1 / 2 ∧
    (lunarLevelCount 1 (binaryWord lowerFactorLeft) : ℝ) +
      lunarLevelCount 1 (binaryWord lowerFactorRight) = 4 ∧
    binaryWord lowerProduct ∈ lunarHoeffdingExtremalSet 2 9 1 := by
  have hprod : maxMinMul (digitSeq (binaryWord lowerFactorLeft))
      (digitSeq (binaryWord lowerFactorRight)) = digitSeq (binaryWord lowerProduct) :=
    (maxMinMul_digitSeq_binary_support_eq_iff lowerFactorLeft lowerFactorRight lowerProduct).mpr
      (by decide)
  have hc : lunarLevelCount 1 (binaryWord lowerProduct) = 4 :=
    (lunarLevelCount_binary_support lowerProduct).trans (by decide)
  have hleft : lunarLevelCount 1 (binaryWord lowerFactorLeft) = 2 :=
    (lunarLevelCount_binary_support lowerFactorLeft).trans (by decide)
  have hright : lunarLevelCount 1 (binaryWord lowerFactorRight) = 2 :=
    (lunarLevelCount_binary_support lowerFactorRight).trans (by decide)
  refine ⟨by norm_num [hc, abs_of_nonpos], by norm_num [hleft, hright], ?_⟩
  by_contra h
  have hfactors := (not_mem_lunarHoeffdingExtremalSet_iff.mp h 1 (by decide) (by decide)).2 _ _ hprod
  norm_num [hleft, hright] at hfactors

end MathlibExtTest.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound
