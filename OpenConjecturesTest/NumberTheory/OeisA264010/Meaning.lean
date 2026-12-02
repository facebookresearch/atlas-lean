/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA264010.Statement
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
open OpenConjectures.NumberTheory.OeisA264010

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA264010.Meaning.boundaryCheck1 :
  squarePronicTriangularPrimeRepresentationCount 0 = 0 := by
  norm_num [squarePronicTriangularPrimeRepresentationCount, Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA264010.Meaning.boundaryCheck2 :
  squarePronicTriangularPrimeRepresentationCount 1 = 0 := by
  norm_num [squarePronicTriangularPrimeRepresentationCount, Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]


-- First admissible source index; supplies an actual representation.
theorem OpenConjecturesTest.NumberTheory.OeisA264010.Meaning.boundaryCheck3 :
  squarePronicTriangularPrimeRepresentationCount 3 = 1 := by
  norm_num [squarePronicTriangularPrimeRepresentationCount, Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA264010.Meaning.nonunitCount4 :
    squarePronicTriangularPrimeRepresentationCount 4 = 1 := by
  norm_num [squarePronicTriangularPrimeRepresentationCount, Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]
