/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NegRLucasPolynomialSecondSum
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- Below the recurrence order both the sum and divisibility contribution vanish.
example (x : ℚ) (y : ℚˣ) : negRLucas 3 x y 1 = 0 := by
  rw [negRLucas_eq_sum' (by decide) (by decide)]
  norm_num

-- The endpoint term remains when the filtered range is empty.
example (x : ℚ) (y : ℚˣ) : negRLucas 2 x y 2 = 2 * (↑y⁻¹ : ℚ) := by
  rw [negRLucas_eq_sum' (by decide) (by decide)]
  norm_num

-- Nonempty reindexing and the divisibility endpoint contribute together.
example : negRLucas 2 (2 : ℚ) 1 6 = 14 := by
  rw [negRLucas_eq_sum' (by decide) (by decide)]
  norm_num [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton, Nat.choose]

#print axioms negRLucas_eq_sum'
