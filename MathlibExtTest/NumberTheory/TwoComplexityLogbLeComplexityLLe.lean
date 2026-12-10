/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoComplexityLogbLeComplexityLLe

open MathlibExt.NumberTheory.TwoComplexityWanted

namespace MathlibExtTest.NumberTheory.TwoComplexityLogbLeComplexityLLe

-- For 9 the quotient is again a multiple of 3.
example : 2 ≤ complexityL 3 9 ∧ complexityL 3 9 ≤ 5 := by
  have hlog : Real.logb (3 : ℝ) (9 : ℝ) = 2 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have h := logb_le_complexityL_le 3 9 (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h
  rw [hlog] at h
  norm_num at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

-- For 6 the quotient is below 3, so the bound uses repeated addition.
example : 1 ≤ complexityL 3 6 ∧ complexityL 3 6 ≤ 4 := by
  have hlog9 : Real.logb (3 : ℝ) (9 : ℝ) = 2 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have h1 : (1 : ℝ) ≤ Real.logb (3 : ℝ) (6 : ℝ) := by
    have hle : Real.logb (3 : ℝ) (3 : ℝ) ≤ Real.logb (3 : ℝ) (6 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rwa [Real.logb_self_eq_one (by norm_num)] at hle
  have h2 : Real.logb (3 : ℝ) (6 : ℝ) < 2 := by
    rw [← hlog9]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h := logb_le_complexityL_le 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h
  have hlo : (1 : ℝ) ≤ (complexityL 3 6 : ℝ) := h1.trans h.1
  have hhi : (complexityL 3 6 : ℝ) < 5 := by linarith [h.2, h2]
  have hc : complexityL 3 6 < 5 := by exact_mod_cast hhi
  exact ⟨by exact_mod_cast hlo, by omega⟩

-- For 15 the quotient exceeds 3 without being a multiple of it.
example : 3 ≤ complexityL 3 15 ∧ complexityL 3 15 ≤ 7 := by
  have hlog9 : Real.logb (3 : ℝ) (9 : ℝ) = 2 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have hlog27 : Real.logb (3 : ℝ) (27 : ℝ) = 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have hlo : (2 : ℝ) < Real.logb (3 : ℝ) (15 : ℝ) := by
    rw [← hlog9]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hhi : Real.logb (3 : ℝ) (15 : ℝ) < 3 := by
    conv_rhs => rw [← hlog27]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h := logb_le_complexityL_le 3 15 (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h
  have hclo : (2 : ℝ) < (complexityL 3 15 : ℝ) := hlo.trans_le h.1
  have hchi : (complexityL 3 15 : ℝ) < 8 := by linarith [h.2, hhi]
  have hclt : complexityL 3 15 < 8 := by exact_mod_cast hchi
  have hcgt : 2 < complexityL 3 15 := by exact_mod_cast hclo
  exact ⟨by omega, by omega⟩

end MathlibExtTest.NumberTheory.TwoComplexityLogbLeComplexityLLe
