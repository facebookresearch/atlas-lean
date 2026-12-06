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

-- An empty input list at capacity zero needs only the capacity's delimiter.
example : encodeInstance [] 0 = [false] ∧
    bitDecode (encodeInstance [] 0) = some (0, ([] : List (ℕ × ℕ))) := by decide +kernel

-- A missing capacity delimiter and an unfinished frame are rejected.
example : bitDecode (α := ℕ × List (ℕ × ℕ)) [] = none ∧
    bitDecode (α := ℕ × List (ℕ × ℕ)) [true] = none := by decide +kernel

-- The smallest power-of-two witness is a fitting item with positive weight and value.
example : (encodeInstance [⟨1, 1⟩] 1).length = 12 ∧ (solve [⟨1, 1⟩] 1).time = 3 := by
  decide +kernel

-- The representation retains positions and separates weights from values.
example : bitDecode (encodeInstance [⟨2, 7⟩, ⟨2, 7⟩, ⟨5, 1⟩] 6) =
    some (6, ([(2, 7), (2, 7), (5, 1)] : List (ℕ × ℕ))) := by decide +kernel

-- A zero-weight item is available exactly once, even when capacity is zero.
example : (solve [⟨0, 7⟩] 0).ret.value = 7 ∧ (solve [⟨0, 7⟩] 0).time = 2 := by decide +kernel

example : (solve [⟨1, 1⟩] 8).time = 10 ∧ (encodeInstance [⟨1, 1⟩] 8).length = 18 := by
  decide +kernel
