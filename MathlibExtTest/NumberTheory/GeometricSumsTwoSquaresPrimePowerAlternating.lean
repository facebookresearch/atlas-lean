/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometricSumsTwoSquaresPrimePowerAlternating

open MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

-- A concrete odd-exponent example checks the alternating signs and the base p.
example : (∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * 5 ^ j) = 20 ^ 2 + 11 ^ 2 := by
  norm_num [Finset.sum_range_succ]

-- A genuine prime-power length uses the exact wanted statement at k = 2.
example : ∃ a b : ℤ,
    (∑ j ∈ Finset.range 25, (-1 : ℤ) ^ j * 5 ^ j) = a ^ 2 + b ^ 2 := by
  simpa using altGeomSumPow_eq_sq_add_sq 5 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms altGeomSumPow_eq_sq_add_sq
