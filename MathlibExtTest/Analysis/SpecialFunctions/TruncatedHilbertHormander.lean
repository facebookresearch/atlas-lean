/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.TruncatedHilbertHormander

open MeasureTheory Real TruncatedHilbertHormander

-- With $\varepsilon=1$ and $N=3$: inside $1<|x|<3$ the kernel is $1/(\pi x)$; outside it vanishes.
example : truncatedHilbertKernel 1 3 2 = (π * 2)⁻¹ := by
  rw [truncatedHilbertKernel, Set.indicator_of_mem]
  norm_num [abs_of_pos]

example : truncatedHilbertKernel 1 3 (1 / 2) = 0 := by
  rw [truncatedHilbertKernel, Set.indicator_of_notMem]
  norm_num [abs_of_pos]

-- The range `ε ∈ (0, 1)`, `N ∈ (8, ∞)`: one constant for every `ε`, `N` and `y`.
example : ∃ c : ℝ, ∀ ε N y : ℝ, ε ∈ Set.Ioo 0 1 → 8 < N →
    ∫ x in {x : ℝ | 2 * |y| ≤ |x|},
      |truncatedHilbertKernel ε N (x - y) - truncatedHilbertKernel ε N x| ≤ c :=
  ⟨8, fun _ _ y hε hN ↦ (hormander_truncatedHilbertKernel hε.1 (by linarith) y).2⟩
