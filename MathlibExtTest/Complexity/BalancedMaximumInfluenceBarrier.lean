/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedMaximumInfluenceBarrier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (balance : (𝔼 x, f x) = 0) :
    ∃ j, 2/(n:ℝ) ≤ boolInfluence f j^2+boolInfluence f j := by
  obtain ⟨j,h⟩ := balanced_maximum_influence_barrier hn f sign balance
  exact ⟨j,h.2.2.2.1⟩
