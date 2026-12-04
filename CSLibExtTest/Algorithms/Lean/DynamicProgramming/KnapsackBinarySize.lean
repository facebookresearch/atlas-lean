/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackBinarySize

/-! # Checks for the dense knapsack table and its input representation -/

open Cslib.Algorithms.Lean.TimeM.Knapsack MetaMathlibExt.BitstringEncoding

-- Capacity eight needs four binary digits; its unary materialization has eight entries.
example : (Computability.encodeNat 8).length = 4 ∧ (List.replicate 8 false).length = 8 := by
  decide +kernel

-- The representation retains positions and separates weights from values.
example : bitDecode (encodeInstance [⟨2, 7⟩, ⟨2, 7⟩, ⟨5, 1⟩] 6) =
    some (6, ([(2, 7), (2, 7), (5, 1)] : List (ℕ × ℕ))) := by decide +kernel

-- A zero-weight item is available exactly once, even when capacity is zero.
example : (solve [⟨0, 7⟩] 0).ret.value = 7 ∧ (solve [⟨0, 7⟩] 0).time = 2 := by decide +kernel

example : (solve [⟨1, 1⟩] 8).time = 10 ∧ (encodeInstance [⟨1, 1⟩] 8).length = 18 := by
  decide +kernel
