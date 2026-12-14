/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EntropyAlphabetGap

open InformationTheory Set Real

namespace MathlibExtTest.InformationTheory.EntropyAlphabetGap

-- For a binary alphabet, the entropy gap peaks at 1/3, not the upper endpoint 1/2.
example : binEntropy (1 / 3) / log 2 - 1 / 3 = logb 2 (3 / 2) ∧
    binEntropy (1 / 2) / log 2 - 1 / 2 < logb 2 (3 / 2) := by
  obtain ⟨_, h, hall⟩ := normalized_qaryEntropy_gap_max (q := 2) le_rfl
  have hend := hall (1 / 2) (by constructor <;> norm_num)
  have hlt := lt_of_le_of_ne hend.1 (fun he ↦ by
    have hbad := hend.2.mp he
    norm_num at hbad)
  constructor
  · convert h using 1 <;> norm_num
  · convert hlt using 1 <;> norm_num

-- Test the sharp threshold itself, including equality, at a different alphabet size.
example : ∀ p ∈ Icc (0 : ℝ) (3 / 4), qaryEntropy 4 p / log 4 - p ≤ logb 4 (7 / 4) := by
  have h := (normalized_qaryEntropy_uniform_gap_iff (q := 4) (ε := logb 4 (7 / 4)) (by decide)).2
  norm_num at h
  intro p hp
  apply sub_le_iff_le_add.mpr
  exact h (by rw [logb, div_mul_cancel₀ _ (log_pos (by norm_num)).ne']) p hp.1 hp.2

end MathlibExtTest.InformationTheory.EntropyAlphabetGap
