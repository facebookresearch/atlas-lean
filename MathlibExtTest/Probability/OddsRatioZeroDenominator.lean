/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddsRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for the totalized odds ratio

* With a zero off-diagonal cell, the totalized division gives odds ratio zero.
* The table with rows `(1, 2)` and `(3, 4)` has odds ratio `2 / 3`, before and after
  `normalizedCells` divides each cell by the total `10`.
-/

@[expose] public section

open ProbabilityTheory

/-- With a zero off-diagonal cell, the totalized odds ratio is zero. -/
example : oddsRatio ![![1, 1], ![0, 1]] = 0 := by
  simp [oddsRatio]

/-- The table with rows `(1, 2)` and `(3, 4)` has odds ratio `4 * 1 / (3 * 2) = 2 / 3`. -/
example : oddsRatio ![![1, 2], ![3, 4]] = 2 / 3 := by
  norm_num [oddsRatio]

/-- `normalizedCells` divides each cell of that table by its total `10`. -/
example : normalizedCells ![![1, 2], ![3, 4]] 0 1 = 1 / 5 := by
  norm_num [normalizedCells, Fin.sum_univ_two]

/-- Normalizing that table keeps its odds ratio `2 / 3`. -/
example : oddsRatio (normalizedCells ![![1, 2], ![3, 4]]) = 2 / 3 := by
  norm_num [oddsRatio, normalizedCells, Fin.sum_univ_two]
