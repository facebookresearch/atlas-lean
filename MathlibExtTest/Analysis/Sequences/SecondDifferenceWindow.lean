/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.SecondDifferenceWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Sequences

open MathlibExt.Analysis.Sequences

-- With second differences in [-2, 1], an increment of three requires exactly
-- seven units of range. A tight window has two extra steps left and one right.
example (W : ℝ) :
    (∃ f : ℤ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ W) ∧
      (∀ i, -2 ≤ f (i + 1) - 2 * f i + f (i - 1) ∧ f (i + 1) - 2 * f i + f (i - 1) ≤ 1) ∧
      f 1 - f 0 = 3) ↔ 7 ≤ W := by
  rw [exists_increment_iff_windows W 1 2 3 (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · intro h
    have h21 := h 2 1
    norm_num at h21
    linarith
  · intro h m n
    have hm : 0 ≤ ((m : ℝ) - 2) * (m - 3 : ℝ) := by
      rcases le_or_gt m 2 with h2 | h2
      · have h' : (m : ℝ) ≤ 2 := by exact_mod_cast h2
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h' : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
        exact mul_nonneg (by linarith) (by linarith)
    linarith [sq_nonneg ((n : ℝ) - 1)]

-- A one-sided zero rate on the whole integer line precludes any positive rise.
example (W B v : ℝ) (hB : 0 ≤ B) (hv : 0 < v) :
    ¬∃ f : ℤ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ W) ∧
      (∀ i, -B ≤ f (i + 1) - 2 * f i + f (i - 1) ∧ f (i + 1) - 2 * f i + f (i - 1) ≤ 0) ∧
      f 1 - f 0 = v := by
  intro hf
  obtain ⟨m, hm⟩ := exists_nat_gt (W / v)
  have hw := (exists_increment_iff_windows W 0 B v le_rfl hB hv.le).mp hf m 0
  push_cast at hw
  linarith [(div_lt_iff₀ hv).mp hm]

end MathlibExtTest.Analysis.Sequences
