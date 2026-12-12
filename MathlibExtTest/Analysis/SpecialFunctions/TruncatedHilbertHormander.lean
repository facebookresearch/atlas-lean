/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.TruncatedHilbertHormander

open MeasureTheory Real TruncatedHilbertHormander

-- Inside the shell the kernel is `1 / (π x)`; outside it vanishes.
example : truncatedHilbertKernel 1 3 2 = (π * 2)⁻¹ := by
  rw [truncatedHilbertKernel, Set.indicator_of_mem]
  norm_num [abs_of_pos]

example : truncatedHilbertKernel 1 3 (1 / 2) = 0 := by
  rw [truncatedHilbertKernel, Set.indicator_of_notMem]
  norm_num [abs_of_pos]

-- Bass's range `ε ∈ (0, 1)`, `N ∈ (8, ∞)`: one constant for every `ε`, `N` and `y`.
example : ∃ c : ℝ, ∀ ε N y : ℝ, ε ∈ Set.Ioo 0 1 → 8 < N →
    ∫ x in {x : ℝ | 2 * |y| ≤ |x|},
      |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x| ≤ c :=
  ⟨8, fun _ _ y hε hN ↦ (hormander_truncatedHilbertKernel hε.1 (by linarith) y).2⟩
