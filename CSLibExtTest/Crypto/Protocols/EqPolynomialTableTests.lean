/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.EqPolynomialTable
import Mathlib.Tactic.NormNum

/-! Tests for the table of equality-polynomial values: the order of its entries, a computed
table and its cost. -/

namespace Cslib.Crypto.Protocols.EqPolynomialTable

-- The points of `{0, 1}^2`, in lexicographic order.
example : cube 2 = [![false, false], ![false, true], ![true, false], ![true, true]] := by
  decide

-- At `r = (3, 5)`: `(1 - 3)(1 - 5), (1 - 3) 5, 3 (1 - 5), 3 · 5`.
example : (eqTable 2 ![(3 : ℚ), 5]).ret = [8, -10, -12, 15] := by
  simp [eqTable, expand, Fin.init]
  norm_num

-- Two stages: one subtraction and two multiplications per entry, `(1 + 2) + (1 + 4) = 8`.
example : (eqTable 2 ![(3 : ℚ), 5]).time = 8 := by
  rw [eqTable_time]
  norm_num

-- The same cost, read off the computation itself.
example : (eqTable 2 ![(3 : ℚ), 5]).time = 8 := by
  simp [eqTable, expand]

-- For `s = 3`: `14` multiplications and `3` subtractions, within `3 · 2 ^ 3 = 24`.
example (r : Fin 3 → ℚ) : (eqTable 3 r).time = 17 := by
  rw [eqTable_time]
  norm_num

example (r : Fin 3 → ℚ) : (eqTable 3 r).time ≤ 24 :=
  (eqTable_spec 3 r).2.2.2.2

-- The table has one entry per point of the cube.
example (r : Fin 5 → ℚ) : (eqTable 5 r).ret.length = 32 := by
  rw [length_eqTable_ret]
  norm_num

end Cslib.Crypto.Protocols.EqPolynomialTable
