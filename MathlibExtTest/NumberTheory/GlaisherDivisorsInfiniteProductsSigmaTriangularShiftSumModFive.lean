/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsSigmaTriangularShiftSumModFive

/-!
# Tests for divisor sums over triangular shifts modulo five

The examples apply the congruence at five, which is five times a triangular number, and
at ten, which is divisible by five but is not five times a triangular number.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 23
(`jis-2024-24.1.6-thm-23`).
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExtTest.NumberTheory.GlaisherDivisorsInfiniteProductsSigmaTriangularShiftSumModFive

open Classical in
example :
    ∑ j ∈ Finset.range (5 + 1), ((σ 1 (2 * 5 + 1 - j * (j + 1)) : ℕ) : ℤ) ≡
      1 [ZMOD 5] := by
  have h : ∃ k : ℕ, 5 * k * (k + 1) / 2 = 5 := ⟨1, by decide⟩
  simpa only [ite_eq_left h] using
    MetaMathlibExt.sigma_triangular_shift_sum_mod_five 5 (by decide)

open Classical in
example :
    ∑ j ∈ Finset.range (10 + 1), ((σ 1 (2 * 10 + 1 - j * (j + 1)) : ℕ) : ℤ) ≡
      0 [ZMOD 5] := by
  have h : ¬ ∃ k : ℕ, 5 * k * (k + 1) / 2 = 10 := by
    rintro ⟨k, hk⟩
    have hp : 5 * k * (k + 1) < (10 + 1) * 2 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mp (by omega)
    have hklt : k < 3 := by nlinarith
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hk
  simpa only [ite_eq_right h] using
    MetaMathlibExt.sigma_triangular_shift_sum_mod_five 10 (by decide)

end MathlibExtTest.NumberTheory.GlaisherDivisorsInfiniteProductsSigmaTriangularShiftSumModFive
