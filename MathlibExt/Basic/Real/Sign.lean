/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The real sign function and the absolute value

Identities relating `Real.sign` to the absolute value: `Real.sign r * |r| = r`,
`Real.sign r * r = |r|` and `r / |r| = Real.sign r` for every real `r`, and
`Real.sign r * Real.sign r = 1` for `r ≠ 0`.

## Main results

* `Real.sign_mul_abs`: `Real.sign r * |r| = r`.
* `Real.sign_mul_self_eq_abs`: `Real.sign r * r = |r|`.
* `Real.div_abs_eq_sign`: `r / |r| = Real.sign r`, with `0 / 0` read as `0`.
* `Real.sign_mul_sign_of_ne_zero`: `Real.sign r * Real.sign r = 1` for `r ≠ 0`.
-/

@[expose] public section

namespace Real

/-- **The sign times the absolute value.** For every real `r`, `Real.sign r * |r| = r`.

Source: derived here. -/
theorem sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · rw [h, abs_zero, mul_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- **The sign times the number.** For every real `r`, `Real.sign r * r = |r|`.

Source: derived here. -/
theorem sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · rw [h, abs_zero, mul_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- **The number over its absolute value.** For every real `r`, `r / |r| = Real.sign r`, with
`x / 0` read as `0`.

Source: derived here. -/
theorem div_abs_eq_sign (r : ℝ) : r / |r| = Real.sign r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self h.ne]
  · rw [h, abs_zero, div_zero, Real.sign_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, div_self h.ne']

/-- **The square of a nonzero sign.** For every real `r ≠ 0`, `Real.sign r * Real.sign r = 1`.

Source: derived here. -/
theorem sign_mul_sign_of_ne_zero {r : ℝ} (h : r ≠ 0) : Real.sign r * Real.sign r = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r h with h' | h' <;> rw [h'] <;> norm_num

end Real
