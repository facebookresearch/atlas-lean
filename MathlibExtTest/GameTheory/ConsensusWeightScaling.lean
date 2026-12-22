/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ConsensusWeightScaling
import Mathlib.Tactic

open MathlibExt.GameTheory.ConsensusWeightScaling

example (w : Bool → Bool → ℝ) (diag : ∀ i, w i i = 0) (pos : ∀ i j, i ≠ j → 0 < w i j) :
    ∃ s : Bool → ℝ, (∀ i, 0 < s i) ∧ ∃ P, Potential w s P := by
  apply (triangle true w diag pos).1.mpr; intro i j; cases i <;> cases j <;> ring
