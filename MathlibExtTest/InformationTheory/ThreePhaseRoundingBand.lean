/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreePhaseRoundingBand
import Mathlib.Tactic

open InformationTheory Set

-- A skew optimal triple beats any design with the same smallest gap but a five-ninths hole.
example : let V:=fun a b c p : ℝ => p/3+2/9*(max 0 (p-a)+max 0 (p-b)+max 0 (p-min c (1-c)))-p^2
    (∀ p∈Icc (0:ℝ) (1/2),V (2/9) (1/3) (4/9) p≤1/36) ∧
      ¬∀ p∈Icc (0:ℝ) (1/2),V (2/9) (2/9) (5/9) p≤1/36 := by
  intro V; have good:=three_phase_rounding_band (2/9) (1/3) (4/9) (by norm_num) (by norm_num)
  have bad:=three_phase_rounding_band (2/9) (2/9) (5/9) (by norm_num) (by norm_num)
  exact ⟨good.2.mpr (by norm_num),fun h => (by norm_num : ¬(5/9:ℝ)≤4/9) (bad.2.mp h).2⟩
