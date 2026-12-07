/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoComplexityTenPowFive
import MathlibExt.NumberTheory.TwoComplexityBinaryExclusions
import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm

/-! # Tests for the 2-complexity of shifted powers of ten -/

open MathlibExt.NumberTheory.TwoComplexityWanted

-- Independently rule out a cost of 18 at m = 0 using the concrete set bits.
example : 19 ≤ complexityL 2 100000 := by
  have hbits : (100000 : ℕ).bitIndices = [5, 7, 9, 10, 15, 16] := by decide
  obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length
    (m := 16) (n := 100000) (by rw [hbits]; decide)
  have hlower := logb_two_add_two_le 16 100000 (by decide) (by decide) (by decide) (by decide)
    hpow hform
  have hlog : (16 : ℝ) < Real.logb 2 ((100000 : ℕ) : ℝ) := by
    calc
      (16 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        norm_num
      _ < _ := Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
  exact_mod_cast (show (18 : ℝ) < (complexityL 2 100000 : ℝ) by linarith only [hlog, hlower])

-- An explicit product gives the upper bound, independently of the theorem.
example : complexityL 2 100000 ≤ 20 := by
  have h4 : CanBuild 2 2 4 := CanBuild.base.add CanBuild.base
  have h10 : CanBuild 2 4 10 := (h4.mul CanBuild.base).add CanBuild.base
  have h100 : CanBuild 2 8 100 := h10.mul h10
  have h1000 : CanBuild 2 12 1000 := h10.mul h100
  exact complexityL_min_le (h100.mul h1000)

-- A client at a nonzero shift uses both sides of the public theorem.
example : 22 ≤ complexityL 2 800000 ∧ complexityL 2 800000 ≤ 23 :=
  complexityL_two_pow_mul_ten_pow_five_bounds 3

-- Three distinct positive powers give the exact cost of the square, without the new theorem.
example : complexityL 2 100 = 8 := by
  have hform : twoComplexityAddTwoForm 6 100 :=
    twoComplexityAddTwoForm_two_pow_add_two_pow_add_two_pow (a := 5) (b := 2)
      (by decide) (by decide) (by decide)
  exact complexityL_eq_add_two_of_form 6 100 (by decide) (by decide) (by decide) (by decide) hform

-- At the upper endpoint, five concrete set bits force a cost of at least 16.
-- Two copies of a build of 100 attain that cost.
example : complexityL 2 10000 = 16 := by
  have hlower := logb_two_add_two_le_of_five_powers 10000 {4, 8, 9, 10, 13}
    (by decide) (by decide) (by decide) (by decide)
  have hlog : (13 : ℝ) < Real.logb 2 (10000 : ℕ) := calc
    (13 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      norm_num
    _ < _ := Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
  have hcost : 15 < complexityL 2 10000 := by
    exact_mod_cast (show (15 : ℝ) < (complexityL 2 10000 : ℝ) by linarith only [hlog, hlower])
  have four : CanBuild 2 2 4 := CanBuild.base.mul CanBuild.base
  have ten : CanBuild 2 4 10 := CanBuild.base.add (four.mul CanBuild.base)
  have hundred := ten.mul ten
  exact le_antisymm (complexityL_min_le (hundred.mul hundred)) hcost

-- Clients at the first exponent and the first exponent needing the five-bit bound.
example : complexityL 2 20 = 5 := complexityL_two_pow_mul_ten_pow_eq 1 1 (by decide) (by decide)

example : complexityL 2 2000 = 13 :=
  complexityL_two_pow_mul_ten_pow_eq 1 3 (by decide) (by decide)
