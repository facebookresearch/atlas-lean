/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.PeakSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation

-- A report error of one raises the two-mark threshold on [0,11] to five.
example (R : ℝ) : (∃ P, PeakSelection 2 11 1 R P ∧
    ∀ y z i, (∀ j ≤ i, y j = z j) → P y i = P z i) ↔ 5 ≤ R := by
  rw [peakSelection_iff (by norm_num) (by norm_num)]
  norm_num
  rcases le_total 0 (R - 2) with h | h
  · rw [max_eq_right h]
    constructor <;> intro <;> linarith
  · rw [max_eq_left h]
    constructor <;> intro <;> linarith

-- Even access to all reports at once cannot help if a single report can
-- conceal either extreme of the interval, however many marks are allowed.
example (k : ℕ) {P : (ℕ → ℝ) → ℕ → Bool} {R : ℝ}
    (h : PeakSelection k 8 4 R P) : 8 ≤ R := by
  by_contra! small
  have b := peakSelection_lower_bound (by norm_num) (by norm_num) h
  rw [max_eq_left (by linarith : R - 2 * 4 ≤ 0)] at b
  linarith

-- With exact readings the k marks split the range into k+1 equal parts.
example (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    IsLeast {R | ∃ P, PeakSelection k M 0 R P ∧
      ∀ y z i, (∀ j ≤ i, y j = z j) → P y i = P z i} (M / ((k : ℝ) + 1)) := by
  have h := isLeast_peakSelection k hM (le_refl 0)
  have hk := Nat.cast_nonneg (α := ℝ) k
  have e : M / ((k : ℝ) + 1) ≤ M := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < k + 1)]
    linarith [mul_nonneg hM hk]
  simpa [min_eq_right e] using h

-- Without marks even exact reports leave only the zero fallback.
example (R : ℝ) : (∃ P, PeakSelection 0 7 0 R P ∧
    ∀ y z i, (∀ j ≤ i, y j = z j) → P y i = P z i) ↔ 7 ≤ R := by
  rw [peakSelection_iff (by norm_num) (by norm_num)]
  simp

end MathlibExtTest.Analysis.Approximation
