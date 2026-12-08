/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA255916.Statement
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
open OpenConjectures.NumberTheory.OeisA255916

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA255916.Meaning.boundaryCheck1 :
  heptagonalOctagonalNonagonalRepresentationCount 0 = 1 := by
  have h1 : (Finset.Icc (-1) 1 : Finset ℤ) = {-1, 0, 1} := by decide
  have h2 : (Finset.Icc (-2) 2 : Finset ℤ) = {-2, -1, 0, 1, 2} := by decide
  norm_num [h1, h2, heptagonalOctagonalNonagonalRepresentationCount,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left,
    product_insert_right, Finset.singleton_product_singleton, Finset.filter_union,
    Finset.filter_singleton, Finset.filter_insert, Int.sqrt]

-- Source-aligned coordinate/count boundary; finite computation is not a conjecture proof.
theorem OpenConjecturesTest.NumberTheory.OeisA255916.Meaning.boundaryCheck2 :
  heptagonalOctagonalNonagonalRepresentationCount 1 = 3 := by
  have h1 : (Finset.Icc (-1) 1 : Finset ℤ) = {-1, 0, 1} := by decide
  have h2 : (Finset.Icc (-2) 2 : Finset ℤ) = {-2, -1, 0, 1, 2} := by decide
  norm_num [h1, h2, heptagonalOctagonalNonagonalRepresentationCount,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left,
    product_insert_right, Finset.singleton_product_singleton, Finset.filter_union,
    Finset.filter_singleton, Finset.filter_insert, Int.sqrt]


-- A nonunit value of the displayed source formula; this does not prove universality.
set_option maxHeartbeats 4000000 in
-- The explicit finite representation calculation needs additional simplification steps.
theorem OpenConjecturesTest.NumberTheory.OeisA255916.Meaning.nonunitCount4 :
    heptagonalOctagonalNonagonalRepresentationCount 4 = 1 := by
  have hbound : (Finset.Icc (-5) 5 : Finset ℤ) = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by
    decide
  have h1 : (Finset.Icc (-1) 1 : Finset ℤ) = {-1, 0, 1} := by decide
  have h2 : (Finset.Icc (-2) 2 : Finset ℤ) = {-2, -1, 0, 1, 2} := by decide
  have hnonneg : (Finset.Icc 0 5 : Finset ℤ) = {0, 1, 2, 3, 4, 5} := by decide
  norm_num [hbound, hnonneg,h1, h2, heptagonalOctagonalNonagonalRepresentationCount,
    Finset.sum_range_succ, Finset.range_add_one, product_insert_left,
    product_insert_right, Finset.singleton_product_singleton, Finset.filter_union,
    Finset.filter_singleton, Finset.filter_insert, Int.sqrt]
