/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA271644.Statement
public import OpenConjecturesTest.NumberTheory.FiniteSearch
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range

@[expose] public section

open OpenConjecturesTest.NumberTheory.FiniteSearch
open OpenConjectures.NumberTheory.OeisA271644

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA271644.Meaning.boundaryCheck1 :
  bilinearRestrictedFourSquareRepresentationCount 0 = 0 := by
  norm_num [bilinearRestrictedFourSquareRepresentationCount, is_square_check,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA271644.Meaning.boundaryCheck2 :
  bilinearRestrictedFourSquareRepresentationCount 1 = 1 := by
  norm_num [bilinearRestrictedFourSquareRepresentationCount, is_square_check,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]


-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA271644.Meaning.nonunitCount3 :
    bilinearRestrictedFourSquareRepresentationCount 3 = 1 := by
  norm_num [bilinearRestrictedFourSquareRepresentationCount, is_square_check,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA271644.Meaning.nonunitCount6 :
    bilinearRestrictedFourSquareRepresentationCount 6 = 4 := by
  norm_num [bilinearRestrictedFourSquareRepresentationCount, is_square_check,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA271644.Meaning.nonunitCount7 :
    bilinearRestrictedFourSquareRepresentationCount 7 = 1 := by
  norm_num [bilinearRestrictedFourSquareRepresentationCount, is_square_check,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]
