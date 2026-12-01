/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.RestrictedCombinationTotalCard

open MetaMathlibExt PowerSeries

-- At length six only adjacency matters, giving 21 independent sets of the path.
example : restrictedCombinationTotal {1, 6} 6 = 21 := by
  rw [restrictedCombinationTotal_eq_card_filter]
  decide

-- At length seven, the 34 independent sets of the path lose the five containing both endpoints.
-- The extra choices in those five sets are ∅, {3}, {4}, {5}, and {3, 5}.
example : restrictedCombinationTotal {1, 6} 7 = 29 := by
  rw [restrictedCombinationTotal_eq_card_filter]
  decide

-- Independently check the vanishing degree-seven coefficient of the product.
example :
    coeff 7 (mk (fun n => (restrictedCombinationTotal {1, 6} n : ℤ)) *
      (1 - X - X ^ 4 - X ^ 5 + 2 * X ^ 6 - 4 * X ^ 7 + 2 * X ^ 8 - 2 * X ^ 10 +
        2 * X ^ 11 - 4 * X ^ 12 + 3 * X ^ 13 - X ^ 14 + 2 * X ^ 16 - X ^ 17 + X ^ 18)) = 0 := by
  let a := restrictedCombinationTotal {1, 6}
  let f : PowerSeries ℤ := mk fun n => (a n : ℤ)
  have h : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 6 = 21 ∧ a 7 = 29 := by
    simp_rw [a, restrictedCombinationTotal_eq_card_filter]
    decide
  obtain ⟨h0, h1, h2, h3, h6, h7⟩ := h
  change coeff 7 (f * _) = _
  norm_num [mul_sub, mul_add, mul_left_comm f, coeff_succ_mul_X 6, coeff_mul_X_pow',
    coeff_ofNat_mul, f, h0, h1, h2, h3, h6, h7]

-- A client can recover the count of the empty subset from the identity.
example : restrictedCombinationTotal {1, 6} 0 = 1 := by
  simpa using congrArg (constantCoeff (R := ℤ)) restrictedCombinationTotal_one_six_genFun
