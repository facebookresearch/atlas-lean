/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.CatalanCapacityRecurrence

open Finset MetaMathlibExt Polynomial LaurentPolynomial

-- No positive tail length fits when n = i + 1.
example : toLaurent (catalanCapacityDist 3 2) =
    toLaurent (catalanMaxEndCapacityDist 2 1) + toLaurent (catalanCapacityDist 2 2) := by
  simpa [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)] using
    catalanCapacityDist_recurrence 3 2 (by decide) (by decide)

-- At (4, 2), 1112 comes from the bounded prefix; 1122, 1222 and 1232 come from the tall
-- penultimate letters; and 1212 is the unique positive gap. Compare the whole Laurent polynomial.
example : toLaurent (catalanCapacityDist 4 2) = 4 + T 1 := by
  have hpre : wordsEndingIn (catalanWords 3) 2 = {![1, 1, 2], ![1, 2, 2]} := by decide
  have hzero₁ : wordCapacity ![1, 1, 2] = 0 := by decide
  have hzero₂ : wordCapacity ![1, 2, 2] = 0 := by decide
  have ha : catalanCapacityDist 3 2 = 2 := by
    rw [catalanCapacityDist, hpre, capacityDist, sum_insert (by decide), sum_singleton,
      hzero₁, hzero₂]
    norm_num
  have hb := (catalanCapacityDist_boundary 3 (by decide)).2
  have hc := (catalanCapacityDist_boundary 2 (by decide)).2.1
  have htail : catalanGrowthWords 1 1 = {![1]} := by decide
  have harea : wordArea ![1] = 1 := by decide
  have hI : Icc 2 3 = {2, 3} := by decide
  rw [catalanCapacityDist_recurrence 4 2 (by decide) (by decide)]
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat, hI, sum_insert (by decide :
    (2 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton, Icc_self, ha, hb.1, hb.2.1, hc,
    map_one, map_ofNat, areaDist, htail, harea, toLaurent_X_pow, toLaurent_X, invert_T,
    pow_one, mul_one, ← T_add]

-- For i = 3 and m = 2, the two admissible tails have unequal areas; inversion followed by
-- the shift q^6 gives the two distinct exponents 3 and 2 (not 9 and 10).
example : (T 6 : LaurentPolynomial ℤ) *
    toLaurent (catalanCapacityDist 3 3) *
      invert (toLaurent (areaDist (catalanGrowthWords 2 2))) = T 3 + T 2 := by
  have htail : catalanGrowthWords 2 2 = {![1, 2], ![2, 2]} := by decide
  have h₁ : wordArea ![1, 2] = 3 := by decide
  have h₂ : wordArea ![2, 2] = 4 := by decide
  rw [(catalanCapacityDist_boundary 3 (by decide)).2.1, areaDist, htail,
    sum_insert (by decide), sum_singleton, h₁, h₂]
  norm_num only [map_one, mul_one, map_add, toLaurent_X_pow, invert_T, mul_add,
    ← T_add, Int.reduceNeg, Int.reduceAdd]

example : wordCapacity ![1, 2, 3, 1, 2, 3] = 3 ∧ wordCapacity ![1, 2, 3, 2, 2, 3] = 2 := by
  decide
