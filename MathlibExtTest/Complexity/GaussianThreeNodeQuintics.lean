/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianThreeNodeQuintics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {w : ℝ} (bad : w ≠ 1/6) : ¬ ∃ b : ℝ, 0 < b ∧ 2*w*b^2=1 ∧ 2*w*b^4=3 := by
  rintro ⟨b,hb,h⟩; exact bad (((gaussian_three_node_quintics.2 b w hb).mp h).2)
