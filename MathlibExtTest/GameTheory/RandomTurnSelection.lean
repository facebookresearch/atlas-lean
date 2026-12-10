/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RandomTurnSelection
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.RandomTurnSelection

-- The first player receives 6 for winning the single item and -2 otherwise.
example : value (fun T : Finset Unit => if () ∈ T then 6 else -2) ∅ {()} = 2 := by
  rw [initial_value]
  have h : ({()} : Finset Unit).powerset = {∅, {()}} := by decide
  norm_num [h]

-- There need not be a single item on the board, or a zero payoff at the empty holding.
example (f : Finset Bool → ℝ) : value f ∅ ∅ = f ∅ := by simp [initial_value]
