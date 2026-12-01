/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TribonacciCanonization
meta import Mathlib.Tactic.Linter.Style -- shake: keep

/-! Tests for leftmost carrying, both boundary updates, and zero padding of canonization runs. -/

namespace MetaMathlibExt

-- The first carry changes 0211 to 1100. Neither of the appended zeros is consumed.
private theorem carry_fixture :
    tribonacciCanonizationRun 1 [2, 1, 1] = some [1, 1, 0, 0] := by decide

example : tribonacciCanonizationRun 3 [2, 1, 1, 0, 0] = some [1, 1, 0, 0, 0, 0] := by
  decide

-- Step 2a changes 02000 to 10001; Step 2b changes 012000 to 100011.
example : tribonacciCanonizationRun 3 [2, 0, 0, 0, 0, 0] = some [1, 0, 0, 0, 1, 0, 0] := by
  decide

private theorem step_b_fixture :
    tribonacciCanonizationRun 3 [1, 2, 0, 0, 0] = some [1, 0, 0, 0, 1, 1] := by decide

example : tribonacciCanonizationRun 3 [1, 2, 0, 0, 0, 0, 0] = some [1, 0, 0, 0, 1, 1, 0, 0] := by
  decide

attribute [local irreducible] tribonacciLeftmostCarry tribonacciCanonizationStep
  tribonacciCanonizationRun

example {result : Option (List Nat)}
    (h : tribonacciCanonizationRun 1 [2, 1, 1, 0, 0] = result) :
    result = some [1, 1, 0, 0, 0, 0] := by
  rw [← h]
  exact tribonacciCanonizationRun_append_zeros _ _ 1 2 (by decide) carry_fixture (by decide)

example {result : Option (List Nat)}
    (h : tribonacciCanonizationRun 3 [1, 2, 0, 0, 0, 0, 0] = result) :
    result = some [1, 0, 0, 0, 1, 1, 0, 0] := by
  rw [← h]
  exact tribonacciCanonizationRun_append_zeros _ _ 3 2 (by decide) step_b_fixture (by decide)

end MetaMathlibExt
