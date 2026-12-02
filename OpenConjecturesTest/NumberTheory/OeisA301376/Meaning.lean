/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA301376.Statement
public import OpenConjecturesTest.NumberTheory.FiniteSearch
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range

@[expose] public section

open OpenConjecturesTest.NumberTheory.FiniteSearch
open OpenConjectures.NumberTheory.OeisA301376

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA301376.Meaning.boundaryCheck1 :
  dyadicHyperbolaFourSquareRepresentationCount 0 = 0 := by
  norm_num [dyadicHyperbolaFourSquareRepresentationCount, dyadicHyperbolaRepresentation,
    Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA301376.Meaning.boundaryCheck2 :
  dyadicHyperbolaFourSquareRepresentationCount 1 = 1 := by
  norm_num [dyadicHyperbolaFourSquareRepresentationCount, dyadicHyperbolaRepresentation,
    Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]


-- Concrete witnesses and an excluded reversed pair exercise the representation predicate.
theorem OpenConjecturesTest.NumberTheory.OeisA301376.Meaning.admissibleWitness :
    dyadicHyperbolaRepresentation 3 2 0 1 2 := by
  refine ⟨by norm_num, by decide, 1, by norm_num, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.OeisA301376.Meaning.excludedReversal :
    ¬ dyadicHyperbolaRepresentation 3 2 0 2 1 := by
  norm_num [dyadicHyperbolaRepresentation]

-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA301376.Meaning.nonunitCount2 :
    dyadicHyperbolaFourSquareRepresentationCount 2 = 1 := by
  norm_num (config := { maxSteps := 1000000 }) [dyadicHyperbolaFourSquareRepresentationCount,
    dyadicHyperbolaRepresentation,
    Finset.sum_range_succ,
    Finset.range_add_one, product_insert_left, product_insert_right,
    Finset.singleton_product_singleton, Finset.filter_union, Finset.filter_singleton,
    Finset.filter_insert, Int.sqrt]
