/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryTwoDigitsCompleteIff
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff

/-! # Tests for complete pairs of negabinary digits -/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryTwoDigitsCompleteIff

open MetaMathlibExt

private def Complete (a₁ a₂ : ℤ) : Prop :=
  ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = a₁ ∨ b j = a₂) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j

example : Complete 4 13 := by
  apply (negabinary_two_digits_complete_iff 4 13 (by norm_num)).mpr
  exact ⟨⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

example : Complete 13 4 := by
  apply (negabinary_two_digits_complete_iff 13 4 (by norm_num)).mpr
  exact ⟨⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

example : Complete (-13) (-4) := by
  apply (negabinary_two_digits_complete_iff (-13) (-4) (by norm_num)).mpr
  exact ⟨⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

example : Complete (-8) 19 := by
  apply (negabinary_two_digits_complete_iff (-8) 19 (by norm_num)).mpr
  exact ⟨⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

example : Complete 2 5 := by
  apply (negabinary_two_digits_complete_iff 2 5 (by norm_num)).mpr
  exact ⟨⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

example : ¬ Complete 2 7 := by
  intro hc
  obtain ⟨m, hm⟩ := ((negabinary_two_digits_complete_iff 2 7 (by norm_num)).mp hc).1
  norm_num only [show |(2 : ℤ) - 7| = 5 by norm_num] at hm
  cases m with
  | zero => norm_num at hm
  | succ n => rw [pow_succ] at hm; omega

example : ¬ Complete (-3) 6 := by
  intro hc
  have h := ((negabinary_two_digits_complete_iff (-3) 6 (by norm_num)).mp hc).2.1
  exact h (by norm_num)

example : ¬ Complete 6 (-3) := by
  intro hc
  have h := ((negabinary_two_digits_complete_iff 6 (-3) (by norm_num)).mp hc).2.2.1
  exact h (by norm_num)

example : ¬ Complete 7 10 := by
  intro hc
  have h := ((negabinary_two_digits_complete_iff 7 10 (by norm_num)).mp hc).2.2.2
  norm_num at h

example : ¬ Complete (-10) (-7) := by
  intro hc
  have h := ((negabinary_two_digits_complete_iff (-10) (-7) (by norm_num)).mp hc).2.2.2
  norm_num at h

example : Complete 1 2 ∧ ¬ max |(1 : ℤ)| |(2 : ℤ)| ≤ 2 * |(1 : ℤ) - 2| - 1 := by
  constructor
  · exact (negabinary_digits_one_a_complete_iff 2).mpr ⟨0, Or.inl (by norm_num)⟩
  · norm_num

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryTwoDigitsCompleteIff
