/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.PazukiHeightComparison

open Real

-- Corollary 1.3 (2) from (1), for any `g ≥ 1`, `r ≥ 2`.
example (g r : ℕ) (hg : 1 ≤ g) (hr : 2 ≤ r) (HΘ HF : ℝ) (hHΘ : 1 ≤ HΘ) (hHF : 1 ≤ HF)
    (h1 : |HΘ - HF / 2| ≤ Pazuki.C₁ g r * log (HΘ + 2)) :
    |HΘ - HF / 2| ≤ Pazuki.C₂ g r * log (min HΘ HF + 2) :=
  Pazuki.abs_sub_le_C₂_mul_log_min g r hg hr HΘ HF hHΘ hHF h1

-- The two one-sided inequalities that Pazuki writes.
example (g r : ℕ) (hg : 1 ≤ g) (hr : 2 ≤ r) (HΘ HF : ℝ) (hHΘ : 1 ≤ HΘ) (hHF : 1 ≤ HF)
    (h1 : |HΘ - HF / 2| ≤ Pazuki.C₁ g r * log (HΘ + 2)) :
    HΘ - HF / 2 ≤ Pazuki.C₂ g r * log (min HΘ HF + 2) ∧
      HF / 2 - HΘ ≤ Pazuki.C₂ g r * log (min HΘ HF + 2) := by
  have h := abs_le.1 (Pazuki.abs_sub_le_C₂_mul_log_min g r hg hr HΘ HF hHΘ hHF h1)
  constructor <;> linarith [h.1, h.2]

-- The case `g = 1`, `r = 2`, at `H_Θ = 1`, `H_F = 2`, where the hypothesis holds trivially.
example : |(1 : ℝ) - 2 / 2| ≤ Pazuki.C₂ 1 2 * log (min 1 2 + 2) :=
  Pazuki.abs_sub_le_C₂_mul_log_min 1 2 le_rfl le_rfl 1 2 le_rfl (by norm_num) (by
    have : 0 ≤ Pazuki.C₁ 1 2 * log (1 + 2) := by
      unfold Pazuki.C₁
      have : 0 ≤ log ((2 : ℕ) ^ (2 * 1) : ℝ) := log_nonneg (by norm_num)
      have : 0 ≤ log ((1 : ℝ) + 2) := log_nonneg (by norm_num)
      positivity
    simpa using this)

#print axioms Pazuki.abs_sub_le_C₂_mul_log_min
