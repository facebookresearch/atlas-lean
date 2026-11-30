/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CircuitArrayXRowOne
import Mathlib.Tactic.NormNum

/-!
# Tests for row one of the one-variable circuit array
-/

open MetaMathlibExt

-- Table 2 specializes at X = 9 to the numerical circuit array (Table 1).
-- Check the first valid column without invoking the row-one closed form.
example : circuitArray 1 2 = (3 * 9 ^ ((2 : ℤ) - 2) * 9 - 1) / (3 * 9 ^ ((2 : ℤ) - 2) * 9 - 3) := by
  norm_num
  exact circuitArray_small.2.2.1

-- The next column has coefficient 27, as in Table 2.
example : circuitArrayX 1 3 = (27 * RatFunc.X - 1) / (27 * RatFunc.X - 3) := by
  rw [circuitArrayX_row_one 3 (by decide)]
  norm_num
