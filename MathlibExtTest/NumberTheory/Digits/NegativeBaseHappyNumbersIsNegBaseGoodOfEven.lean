/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseGoodOfEven
import Mathlib.Tactic.NormNum

/-!
# Tests for good sets in even negative bases

Concrete good sets in the bases $-4$, $-6$, $-8$, $-10$, $-12$ and $-20$, common shifts of three
consecutive integers onto the nontrivial cycle $(6, 14)$ of $S_{2,-4}$ and of the pair $5$ and $77$
onto the cycle $(2, 4, 16, 33, 11, 51, 29, 30)$ of $S_{2,-6}$, and a common shift of ten consecutive
integers onto the fixed point $1$ of $S_{2,-14}$, for Theorem 3.2 of Helen G. Grundman, *Closing an
Open Problem on Negative Base Happy Numbers*, The Fibonacci Quarterly 62 (2024), Article
62-2/grundman11162023.
-/

namespace MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseGoodOfEven

open MetaMathlibExt

/-! The bases `-10 ≤ b ≤ -4` and the bases `b ≤ -12` are handled separately in the proof. -/

example : IsNegBaseGood (-4) {1, 2, 3, 4, 5} :=
  isNegBaseGood_of_even _ (by norm_num) (by decide) _ (by decide)

example : IsNegBaseGood (-6) {3, 10, 72, 216} :=
  isNegBaseGood_of_even _ (by norm_num) (by decide) _ (by decide)

example : IsNegBaseGood (-8) {1, 128, 129} :=
  isNegBaseGood_of_even _ (by norm_num) (by decide) _ (by decide)

example : IsNegBaseGood (-10) {7, 100, 1000} :=
  isNegBaseGood_of_even _ (by norm_num) (by decide) _ (by decide)

example : IsNegBaseGood (-12) {1, 2, 145, 300} :=
  isNegBaseGood_of_even _ (by norm_num) (by decide) _ (by decide)

example : IsNegBaseGood (-20) {5, 6, 800, 801} :=
  isNegBaseGood_of_even _ (by norm_num) (by decide) _ (by decide)

/-- `(6, 14)` is a cycle of the base `-4` digit-square map. -/
theorem six_mem_cycles_neg_four : (6 : ℤ) ∈ negBaseSqDigitCycles (-4) :=
  ⟨by norm_num, 2, by norm_num, by decide⟩

/-- Three consecutive integers are sent together onto the cycle `(6, 14)` in base `-4`. -/
example : ∃ n : ℤ, 0 < n ∧ ∃ k : ℕ, 0 < k ∧ (negBaseSqDigitSum (-4))^[k] (1 + n) = 6 ∧
    (negBaseSqDigitSum (-4))^[k] (2 + n) = 6 ∧ (negBaseSqDigitSum (-4))^[k] (3 + n) = 6 := by
  obtain ⟨n, hn, k, hk, h⟩ := isNegBaseGood_of_even (-4) (by norm_num) (by decide) {1, 2, 3}
    (by decide) 6 six_mem_cycles_neg_four
  exact ⟨n, hn, k, hk, h 1 (by simp), h 2 (by simp), h 3 (by simp)⟩

/-- `2` lies on the cycle `(2, 4, 16, 33, 11, 51, 29, 30)` of the base `-6` digit-square map. -/
theorem two_mem_cycles_neg_six : (2 : ℤ) ∈ negBaseSqDigitCycles (-6) :=
  ⟨by norm_num, 8, by norm_num, by decide⟩

/-- Two integers far apart are sent together onto a cycle of length `8` in base `-6`. -/
example : ∃ n : ℤ, 0 < n ∧ ∃ k : ℕ, 0 < k ∧ (negBaseSqDigitSum (-6))^[k] (5 + n) = 2 ∧
    (negBaseSqDigitSum (-6))^[k] (77 + n) = 2 := by
  obtain ⟨n, hn, k, hk, h⟩ := isNegBaseGood_of_even (-6) (by norm_num) (by decide) {5, 77}
    (by decide) 2 two_mem_cycles_neg_six
  exact ⟨n, hn, k, hk, h 5 (by simp), h 77 (by simp)⟩

/-- `1` is a fixed point of the base `-14` digit-square map. -/
theorem one_mem_cycles_neg_fourteen : (1 : ℤ) ∈ negBaseSqDigitCycles (-14) :=
  ⟨by norm_num, 1, by norm_num, by decide⟩

/-- Ten consecutive integers are sent together onto the fixed point `1` in base `-14`. -/
example : ∃ n : ℤ, 0 < n ∧ ∃ k : ℕ, 0 < k ∧
    ∀ i : ℕ, i < 10 → (negBaseSqDigitSum (-14))^[k] (n + i) = 1 := by
  obtain ⟨n, hn, k, hk, h⟩ := isNegBaseGood_of_even (-14) (by norm_num) (by decide)
    ((Finset.range 10).image fun i : ℕ => (i : ℤ) + 1) (by decide) 1 one_mem_cycles_neg_fourteen
  refine ⟨n + 1, by omega, k, hk, fun i hi => ?_⟩
  have := h ((i : ℤ) + 1) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
  rwa [show (i : ℤ) + 1 + n = n + 1 + i by omega] at this

end MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseGoodOfEven
