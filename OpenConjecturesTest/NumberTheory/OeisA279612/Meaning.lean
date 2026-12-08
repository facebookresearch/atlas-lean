/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA279612.Statement
public import OpenConjecturesTest.NumberTheory.FiniteSearch
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range

@[expose] public section

open OpenConjecturesTest.NumberTheory.FiniteSearch
open OpenConjectures.NumberTheory.OeisA279612

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA279612.Meaning.boundaryCheck1 :
  powerOfFourLinearFormRepresentationCount 0 = 0 := by
  have hlog : Nat.log 4 4 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by decide : (4 : ℕ) ^ 1 ≤ 4) (by
    decide)
  norm_num [hlog, powerOfFourLinearFormRepresentationCount, Q, Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA279612.Meaning.boundaryCheck2 :
  powerOfFourLinearFormRepresentationCount 1 = 1 := by
  have hlog : Nat.log 4 4 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by decide : (4 : ℕ) ^ 1 ≤ 4) (by
    decide)
  norm_num [hlog, powerOfFourLinearFormRepresentationCount, Q, Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]


-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA279612.Meaning.nonunitCount4 :
    powerOfFourLinearFormRepresentationCount 4 = 2 := by
  have hlogNonunit : Nat.log 4 7 = 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide : 4 ^ 1 ≤ 7) (by decide : 7 < 4 ^ (1 + 1))
  have hlog : Nat.log 4 4 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by decide : (4 : ℕ) ^ 1 ≤ 4) (by
    decide)
  norm_num [hlogNonunit,hlog, powerOfFourLinearFormRepresentationCount, Q, Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]
