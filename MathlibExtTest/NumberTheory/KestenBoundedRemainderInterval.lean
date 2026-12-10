/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KestenBoundedRemainderInterval

/-!
# Tests for Kesten's interval-length criterion

The tests derive unbounded discrepancy for rotation by `√2` on the proper intervals
`[1/4, 3/4)` and `[1/8, 3/8)`, whose lengths are nonintegral rationals.

Source: H. Kesten, On a conjecture of Erdős and Szüsz related to uniform distribution mod 1, Acta
Arith. 12 (1966/67), 193-212.
-/

namespace MathlibExtTest.NumberTheory.KestenBoundedRemainderInterval

open MathlibExt.NumberTheory.KestenBoundedRemainderIntervalWanted

private theorem rational_length_not_orbit (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∃ k j : ℤ, (q : ℝ) = k * Real.sqrt 2 + j := by
  rintro ⟨k, j, hkj⟩
  by_cases hk : k = 0
  · have hq0r : 0 < (q : ℝ) := by exact_mod_cast hq0
    have hq1r : (q : ℝ) < 1 := by exact_mod_cast hq1
    simp only [hk, Int.cast_zero, zero_mul, zero_add] at hkj
    rw [hkj] at hq0r hq1r
    have hj0 : 0 < j := by exact_mod_cast hq0r
    have hj1 : j < 1 := by exact_mod_cast hq1r
    omega
  · exact ((irrational_sqrt_two.intCast_mul hk).add_intCast j).ne_rat q hkj.symm

private theorem unbounded_for_rational_length (u v : ℝ) (q : ℚ)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hlen : v - u = q) (C : ℝ) :
    ∃ n : ℕ,
      C < |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Int.fract (Real.sqrt 2 * m) ∈ Set.Ico u v}.ncard : ℝ) -
        n * (v - u)| := by
  by_contra! h
  apply rational_length_not_orbit q hq0 hq1
  simpa only [hlen] using boundedRemainderIntervalLength_holds
    (Real.sqrt 2) u v irrational_sqrt_two hu huv hv ⟨C, h⟩

example (C : ℝ) :
    ∃ n : ℕ,
      C < |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧
        Int.fract (Real.sqrt 2 * m) ∈ Set.Ico (1 / 4 : ℝ) (3 / 4)}.ncard : ℝ) -
          n * (1 / 2 : ℝ)| := by
  simpa only [show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num] using
    unbounded_for_rational_length (1 / 4) (3 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C

example (C : ℝ) :
    ∃ n : ℕ,
      C < |({m : ℕ | 1 ≤ m ∧ m ≤ n ∧
        Int.fract (Real.sqrt 2 * m) ∈ Set.Ico (1 / 8 : ℝ) (3 / 8)}.ncard : ℝ) -
          n * (1 / 4 : ℝ)| := by
  simpa only [show (3 / 8 : ℝ) - 1 / 8 = 1 / 4 by norm_num] using
    unbounded_for_rational_length (1 / 8) (3 / 8) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C

end MathlibExtTest.NumberTheory.KestenBoundedRemainderInterval
