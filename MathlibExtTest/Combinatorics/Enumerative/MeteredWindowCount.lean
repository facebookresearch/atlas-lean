/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ClassicalMeteredParkingFunctions

open MetaMathlibExt

private def prefs : Fin 4 → Fin 4 := Fin.cons 1 ![0, 2, 3]

-- Cars 2, 3, and 4 prefer spots 1, 3, and 4. Only car 2 is counted at threshold 2.
example : (Finset.univ.filter fun k : Fin 4 =>
    2 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ 2 + 2 ∧ (prefs k : ℕ) + 1 ≤ 2) = {1} := by
  decide

-- The same shifted window attains the lower bound: 3 + 2 = 1 + 4.
example : 2 + 1 + 2 ≤ (Finset.univ.filter fun k : Fin 4 =>
    2 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ 2 + 2 ∧ (prefs k : ℕ) + 1 ≤ 2).card + 4 := by
  have hclassical : IsPartialParkingFunction 4 4 prefs :=
    (isPartialParkingFunction_cons_iff (1 : Fin 4) ![0, 2, 3]).2 (by decide)
  exact metered_window_count_ge (hclassical.isMeteredParkingFunction (by decide) 2) 2 2
    (by decide) (by decide)

-- For meter zero, the last singleton window is counted at threshold 4 but not at 3.
example : (Finset.univ.filter fun k : Fin 4 =>
    4 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ 4 ∧ (prefs k : ℕ) + 1 ≤ 4).card = 1 ∧
    (Finset.univ.filter fun k : Fin 4 =>
      4 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ 4 ∧ (prefs k : ℕ) + 1 ≤ 3).card = 0 := by
  decide
