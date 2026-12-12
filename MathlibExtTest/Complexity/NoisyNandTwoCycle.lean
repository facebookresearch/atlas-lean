/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyNandTwoCycle
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ¬∃ x y : ℝ, x∈Set.Icc 0 1 ∧ y∈Set.Icc 0 1 ∧ x<y ∧
    1-(3/4)*x^2=y ∧ 1-(3/4)*y^2=x := by
  have h := (noisy_nand_two_cycle (3/4) (by constructor <;> norm_num)).2.2.2.1
  exact fun e => (lt_irrefl _) (h.mp e)
