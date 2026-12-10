/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.QuadraticPositiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the positive roots of a real quadratic

Each case of `Real.ncard_setOf_pos_quadratic_eq_zero` on a quadratic with known roots:
`t² - 3t + 2 = (t - 1)(t - 2)` (two positive roots, also computed directly as `{1, 2}`),
`t² - 1` (roots `±1`, one positive), `t² - t` (roots `0` and `1`, one positive), `t² + t` (roots `0`
and `-1`, none), `t² - 2t + 1 = (t - 1)²` (a double root, one), `t² + 3t + 2` (roots `-1` and `-2`,
none) and `t² + 1` (no real root). With leading coefficient `2`, `2t² - 6t + 4 = 2(t - 1)(t - 2)`
has two positive roots. The positive roots of `t² - 3t + 2` form a finite set.

`Real.setOf_pos_quadratic_eq_zero_eq_pair` gives the positive roots of `t² - 3t + 2` as `{1, 2}`,
and `Real.setOf_pos_quadratic_eq_zero_eq_singleton` those of `t² - 2t + 1` as `{1}`.
-/

@[expose] public section

open Set

namespace MathlibExtTest.Algebra.QuadraticPositiveRoots

open Real

/-- The positive roots of `t² - 3t + 2`, computed directly: `1` and `2`. -/
theorem setOf_pos_roots_eq : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-3) * t + 2 = 0} = {1, 2} := by
  ext t
  simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨_, h⟩
    have h' : (t - 1) * (t - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-3) * t + 2 = 0}.ncard = 2 := by
  rw [ncard_setOf_pos_quadratic_eq_zero one_pos]
  norm_num [discrim]

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-3) * t + 2 = 0}.ncard = 2 := by
  rw [setOf_pos_roots_eq, ncard_pair (by norm_num)]

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-3) * t + 2 = 0}.Finite :=
  finite_setOf_pos_quadratic_eq_zero one_ne_zero (-3) 2

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + 0 * t + (-1) = 0}.ncard = 1 := by
  rw [ncard_setOf_pos_quadratic_eq_zero one_pos]
  norm_num

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-1) * t + 0 = 0}.ncard = 1 := by
  rw [ncard_setOf_pos_quadratic_eq_zero one_pos]
  norm_num

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + 1 * t + 0 = 0}.ncard = 0 := by
  rw [ncard_setOf_pos_quadratic_eq_zero one_pos]
  norm_num

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-2) * t + 1 = 0}.ncard = 1 := by
  rw [ncard_setOf_pos_quadratic_eq_zero one_pos]
  norm_num [discrim]

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + 3 * t + 2 = 0}.ncard = 0 := by
  rw [ncard_setOf_pos_quadratic_eq_zero one_pos]
  norm_num [discrim]

example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + 0 * t + 1 = 0}.ncard = 0 := by
  rw [ncard_setOf_pos_quadratic_eq_zero one_pos]
  norm_num [discrim]

example : {t : ℝ | 0 < t ∧ 2 * t ^ 2 + (-6) * t + 4 = 0}.ncard = 2 := by
  rw [ncard_setOf_pos_quadratic_eq_zero two_pos]
  norm_num [discrim]

/-- The positive roots of `t² - 3t + 2`, from `Real.setOf_pos_quadratic_eq_zero_eq_pair`: `1` and
`2`. -/
example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-3) * t + 2 = 0} = {1, 2} := by
  have hΔ : discrim (1 : ℝ) (-3) 2 = 1 := by norm_num [discrim]
  rw [setOf_pos_quadratic_eq_zero_eq_pair one_pos (by norm_num) (by norm_num)
    (by rw [hΔ]; norm_num), hΔ, Real.sqrt_one]
  norm_num

/-- The positive roots of `t² - 2t + 1`, from `Real.setOf_pos_quadratic_eq_zero_eq_singleton`:
only `1`. -/
example : {t : ℝ | 0 < t ∧ 1 * t ^ 2 + (-2) * t + 1 = 0} = {1} := by
  rw [setOf_pos_quadratic_eq_zero_eq_singleton one_pos (by norm_num) (by norm_num [discrim])]
  norm_num

end MathlibExtTest.Algebra.QuadraticPositiveRoots
