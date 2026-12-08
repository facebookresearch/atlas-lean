/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA282091.Statement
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
open OpenConjectures.NumberTheory.OeisA282091

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA282091.Meaning.boundaryCheck1 :
  orderedCubicLinearFourSquareRepresentationCount 0 = 1 := by
  have hcube : is_perfect_cube 0 := ⟨0, by norm_num⟩
  have hcube1 : is_perfect_cube 1 := ⟨1, by norm_num⟩
  have hcubem1 : is_perfect_cube (-1) := ⟨-1, by norm_num⟩
  norm_num [hcube, hcube1, hcubem1, orderedCubicLinearFourSquareRepresentationCount,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA282091.Meaning.boundaryCheck2 :
  orderedCubicLinearFourSquareRepresentationCount 1 = 2 := by
  have hcube : is_perfect_cube 0 := ⟨0, by norm_num⟩
  have hcube1 : is_perfect_cube 1 := ⟨1, by norm_num⟩
  have hcubem1 : is_perfect_cube (-1) := ⟨-1, by norm_num⟩
  norm_num [hcube, hcube1, hcubem1, orderedCubicLinearFourSquareRepresentationCount,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]


-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA282091.Meaning.nonunitCount2 :
    orderedCubicLinearFourSquareRepresentationCount 2 = 1 := by
  have hcube : is_perfect_cube 0 := ⟨0, by norm_num⟩
  have hcube1 : is_perfect_cube 1 := ⟨1, by norm_num⟩
  have hcubem1 : is_perfect_cube (-1) := ⟨-1, by norm_num⟩
  norm_num [hcube, hcube1, hcubem1, orderedCubicLinearFourSquareRepresentationCount,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]
