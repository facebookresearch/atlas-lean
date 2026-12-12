/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.IntegralTest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Tests for the integral test

* The harmonic series diverges: `∫_1^b x⁻¹ dx = log b` has no finite limit.
* `k = 1` in the tail estimate: `∑_{n ≥ 1} 1 / n ^ 2` lies in `[1, 2]`.
* A negative starting point: the bounds for `x ↦ 1 / (x + 3) ^ 2` from `k = -2`.
-/

namespace MathlibExtTest.Analysis.Series.IntegralTest

open Finset Filter Topology Set MathlibExt.Analysis.Series

/-- The harmonic series diverges, by the integral test. -/
example : ¬ ∃ S, Tendsto (fun N : ℕ => ∑ n ∈ range N, (((1 : ℤ) : ℝ) + n)⁻¹) atTop (𝓝 S) := by
  have hf : AntitoneOn (fun x : ℝ => x⁻¹) (Ici ((1 : ℤ) : ℝ)) := by
    intro x hx y hy hxy
    simp only [Int.cast_one, Set.mem_Ici] at hx hy
    exact inv_anti₀ (by linarith) hxy
  have hf0 : ∀ x : ℝ, ((1 : ℤ) : ℝ) ≤ x → 0 ≤ x⁻¹ := fun x hx => by
    simp only [Int.cast_one] at hx
    positivity
  rw [exists_tendsto_sum_iff_exists_tendsto_integral_of_antitoneOn hf hf0]
  rintro ⟨I, hI⟩
  have hlog : Tendsto (fun b : ℝ => ∫ x in ((1 : ℤ) : ℝ)..b, x⁻¹) atTop atTop := by
    refine Real.tendsto_log_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    rw [Int.cast_one, integral_inv_of_pos one_pos (by linarith), div_one]
  exact not_tendsto_nhds_of_tendsto_atTop hlog I hI

/-- `k = 1`: the sum of `1 / n ^ 2` over `n ≥ 1` lies between `1` and `2`. -/
example : ∃ S, Tendsto (fun N : ℕ => ∑ n ∈ range N, 1 / ((1 : ℝ) + n) ^ 2) atTop (𝓝 S) ∧
    1 ≤ S ∧ S ≤ 2 := by
  obtain ⟨S, hS, h1, h2⟩ := exists_tendsto_sum_one_div_sq_and_bounds 1 le_rfl
  refine ⟨S, by simpa using hS, by simpa using h1, by norm_num at h2; linarith⟩

/-- A negative starting point: `k = -2` for `x ↦ 1 / (x + 3) ^ 2`, which is decreasing and
positive on `[-2, ∞)`. -/
example {S I : ℝ}
    (hS : Tendsto (fun N : ℕ => ∑ n ∈ range N, 1 / ((((-2 : ℤ) : ℝ) + n) + 3) ^ 2) atTop (𝓝 S))
    (hI : Tendsto (fun b : ℝ => ∫ x in ((-2 : ℤ) : ℝ)..b, 1 / (x + 3) ^ 2) atTop (𝓝 I)) :
    I ≤ S ∧ S ≤ 1 + I := by
  have hf : AntitoneOn (fun x : ℝ => 1 / (x + 3) ^ 2) (Ici ((-2 : ℤ) : ℝ)) := by
    intro x hx y hy hxy
    simp only [Int.cast_neg, Int.cast_ofNat, Set.mem_Ici] at hx hy
    have hx0 : 0 < x + 3 := by linarith
    exact one_div_le_one_div_of_le (pow_pos hx0 2) (pow_le_pow_left₀ hx0.le (by linarith) 2)
  have h := le_and_le_add_of_tendsto_sum_of_tendsto_integral hf hS hI
  norm_num at h
  exact h

end MathlibExtTest.Analysis.Series.IntegralTest
