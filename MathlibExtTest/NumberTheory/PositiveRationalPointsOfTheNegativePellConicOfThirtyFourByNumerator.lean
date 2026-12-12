/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PositiveRationalPointsOfTheNegativePellConicOfThirtyFourByNumerator

open MetaMathlibExt

example : Nat.card {v : ℚ × ℚ // 0 < v.1 ∧ 0 < v.2 ∧ v.1 ^ 2 - 34 * v.2 ^ 2 = -1 ∧
    v.2.num = 65} = 8 := by
  refine (positive_rational_points_negative_pell_thirty_four 65 (by decide)).trans ?_
  decide +kernel

example : ((27 / 11, 5 / 11) : ℚ × ℚ) ∈
    ({(29 / 3, 5 / 3), (27 / 11, 5 / 11), (11 / 27, 5 / 27), (3 / 29, 5 / 29)} :
      Finset (ℚ × ℚ)) :=
  (worked_positive_points_negative_pell_thirty_four _).1.mp (by decide +kernel)
