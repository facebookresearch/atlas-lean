/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HouseholdReproductionNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for household case counts with no global transmission -/

namespace DomainsTest.Biology.Epidemiology.HouseholdReproductionNumber

open Filter Topology
open WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted

-- These counts all come from the initial household.
example : expectedCases 0 ![1, 2, 3] 0 = 1 ∧ expectedCases 0 ![1, 2, 3] 1 = 2 ∧
    expectedCases 0 ![1, 2, 3] 2 = 3 := by
  norm_num [expectedCases_zero]

-- Check the entire zero tail independently of the limit theorem, starting at generation 3.
example (n : ℕ) (hn : 3 ≤ n) : expectedCases 0 ![1, 2, 3] n ^ ((1 : ℝ) / n) = 0 := by
  rw [expectedCases_zero, dite_eq_right (not_lt_of_ge hn)]
  exact Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

-- The same concrete data are accepted by the limit theorem.
example : Tendsto (fun n : ℕ => expectedCases 0 ![1, 2, 3] n ^ ((1 : ℝ) / n)) atTop (𝓝 0) := by
  apply tendsto_expectedCases_rpow_of_zero (by decide : 0 < 3)
  · rfl
  · intro i
    fin_cases i <;> norm_num

end DomainsTest.Biology.Epidemiology.HouseholdReproductionNumber
