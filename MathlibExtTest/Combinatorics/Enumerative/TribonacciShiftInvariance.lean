/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

namespace MetaMathlibExt

private def dot (digits weights : List ℕ) : ℕ := (digits.zipWith (· * ·) weights).sum

-- Two successive carries turn the binary word into the single digit of weight 44.
example : dot [1, 1, 1, 0, 1, 1] [1, 2, 4, 7, 13, 24] = 44 := by decide

example : dot [1, 1, 1, 0, 1, 1] [2, 4, 7, 13, 24, 44] = 81 := by decide

example : dot [0, 0, 0, 0, 0, 0, 1] [2, 4, 7, 13, 24, 44, 81] = 81 := by decide

private theorem padded_canonical : IsTribonacciRepr [0, 0, 0, 0, 0, 0, 1, 0] 44 := by
  constructor
  · simp
  · exact ⟨by decide, by decide⟩

private theorem two_carry_value : tribonacciValue [1, 1, 1, 0, 1, 1] = 44 := by decide

example : tribonacciValue (0 :: [0, 0, 0, 0, 0, 0, 1, 0]) =
    dot [0, 0, 0, 0, 0, 0, 1] [2, 4, 7, 13, 24, 44, 81] := by decide

attribute [local irreducible] tribonacciValue IsTribonacciRepr

-- The shifted equality must use the public theorem, not reduction of the values.
example : tribonacciValue (0 :: [1, 1, 1, 0, 1, 1]) =
    tribonacciValue (0 :: [0, 0, 0, 0, 0, 0, 1, 0]) :=
  tribonacciValue_cons_zero_of_noncanonical _ _ 44 (by simp) two_carry_value padded_canonical

end MetaMathlibExt
