/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.NatFloor

/-!
# Tests for interval integrals of functions of the integer part

The integral of `x ↦ ⌊x⌋₊` from `0` to `3` is `0 + 1 + 2 = 3`, and over `[2, 3]` it is `2`; the
shift by one at `X = 5/2`; a vector-valued step function in `ℝ × ℝ`; and the unique point `Y = 1`
where the integral of the geometric masses `(1/2) (1/2)ⁿ`, which sum to `1`, reaches `1/2`.
-/

@[expose] public section

namespace MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.NatFloor

-- `∫₀^3 ⌊x⌋₊ dx = 0 + 1 + 2`.
example : ∫ x in (0 : ℝ)..((3 : ℕ) : ℝ), (⌊x⌋₊ : ℝ) = 3 := by
  rw [intervalIntegral.integral_comp_natFloor_eq_sum (fun n => (n : ℝ)) 3]
  norm_num [Finset.sum_range_succ]

-- Over `[2, 3]` the integrand is `2`.
example : ∫ x in ((2 : ℕ) : ℝ)..((2 + 1 : ℕ) : ℝ), (⌊x⌋₊ : ℝ) = 2 := by
  rw [intervalIntegral.integral_comp_natFloor_succ (fun n => (n : ℝ)) 2]
  norm_num

-- The shift by one at `X = 5/2`, for `f n = n`, which vanishes at `0`.
example : ∫ x in (0 : ℝ)..(5 / 2), (⌊x⌋₊ : ℝ) =
    ∫ x in (0 : ℝ)..(5 / 2 - 1), ((⌊x⌋₊ + 1 : ℕ) : ℝ) :=
  intervalIntegral.integral_comp_natFloor_eq_integral_sub_one (fun n => (n : ℝ)) (by simp)
    (by norm_num)

-- A vector-valued step function: the integral is taken coordinatewise.
example : ∫ x in (0 : ℝ)..((2 : ℕ) : ℝ), ((⌊x⌋₊ : ℝ), (1 : ℝ)) = (1, 2) := by
  rw [intervalIntegral.integral_comp_natFloor_eq_sum (fun n => ((n : ℝ), (1 : ℝ))) 2]
  simp [Finset.sum_range_succ]
  norm_num

-- Geometric masses `(1/2) (1/2)ⁿ` with sum `1`: exactly one `Y > 0` gives the value `1/2`.
example : ∃! Y : ℝ, 0 < Y ∧ ∫ x in (0 : ℝ)..Y, (1 / 2 : ℝ) * (1 / 2) ^ ⌊x⌋₊ = 1 / 2 := by
  have hS : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2) ^ n) 1 := by
    simpa using hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  exact existsUnique_pos_integral_comp_natFloor_eq (h := fun n => (1 / 2 : ℝ) * (1 / 2) ^ n)
    (fun n => by positivity) hS (by norm_num) (by norm_num)

-- That point is `Y = 1`, where the integral is the first mass.
example : ∫ x in (0 : ℝ)..((1 : ℕ) : ℝ), (1 / 2 : ℝ) * (1 / 2) ^ ⌊x⌋₊ = 1 / 2 := by
  rw [intervalIntegral.integral_comp_natFloor_eq_sum (fun n => (1 / 2 : ℝ) * (1 / 2) ^ n) 1]
  simp

end MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.NatFloor
