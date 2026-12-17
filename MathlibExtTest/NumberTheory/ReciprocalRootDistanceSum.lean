/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReciprocalRootDistanceSum
import Mathlib.Tactic.Ring

/-! # Tests for reciprocal root distances -/

open Complex Finset MetaMathlibExt

private theorem exp_even_arg (a : ℕ) :
    exp (2 * Real.pi * I * (((a * 2 : ℕ) : ℤ) : ℂ) / 4) = (-1 : ℂ) ^ (a : ℤ) := by
  rw [show 2 * Real.pi * I * (((a * 2 : ℕ) : ℤ) : ℂ) / 4 =
    (a : ℤ) * ((Real.pi : ℂ) * I) by push_cast; ring,
    exp_int_mul, exp_pi_mul_I]

-- The two odd indices are retained; both give the root −1 and contribute 1/2.
example : (∑ a ∈ range 4 with ¬ 4 ∣ a * 2,
    1 / ‖1 - exp (2 * Real.pi * I * (((a * 2 : ℕ) : ℤ) : ℂ) / 4)‖) = 1 := by
  have h₂ := exp_even_arg 1
  have h₆ := exp_even_arg 3
  norm_num at h₂ h₆
  rw [sum_filter]
  norm_num [sum_range_succ, h₂, h₆]

-- A negative sign and a nontrivial gcd are both allowed by the public bound.
example :
    ∑ a ∈ range 6 with ¬ 6 ∣ a * 3,
        1 / ‖1 - exp (2 * Real.pi * I * ((-1 * (a * 3 : ℕ) : ℤ) : ℂ) / 6)‖ ≤ 3 := by
  have h := (sum_inv_norm_one_sub_additive_character (q := 6) (ℓ := 3) (s := -1)
    (by decide) (by decide) (Or.inr rfl)).1
  convert h using 1
  have he : Real.exp 1 * 6 / (2 * (Nat.gcd 3 6 : ℝ)) = Real.exp 1 := by norm_num
  norm_num [he, Real.log_exp]

-- If every angle is excluded, the sum is zero, not an ill-defined term.
example : (∑ a ∈ range 2 with ¬ 2 ∣ a * 2,
    1 / ‖1 - exp (2 * Real.pi * I * (((a * 2 : ℕ) : ℤ) : ℂ) / 2)‖) = 0 := by
  simp
