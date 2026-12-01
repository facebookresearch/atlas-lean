/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.DistinctSubsetSumsReciprocal

open MathlibExt.NumberTheory.DistinctSubsetSumsReciprocalErdosProblem350Wanted

-- The eight subsets of {1, 2, 4} have sums 0 through 7.
example : (({1, 2, 4} : Finset ℕ).powerset.image fun X => ∑ n ∈ X, n) = Finset.range 8 :=
  by decide +kernel

-- This concrete sum checks the strict bound without using the theorem under test.
example : (∑ n ∈ ({1, 2, 4} : Finset ℕ), (1 : ℝ) / n) = 7 / 4 := by
  norm_num [Finset.sum_insert]

example : (∑ n ∈ (∅ : Finset ℕ), (1 : ℝ) / n) < 2 := by norm_num

-- Check that the original proposition is inhabited by the proved public declaration.
example : reciprocalSumLtTwoOfDistinctSubsetSums :=
  reciprocalSumLtTwoOfDistinctSubsetSums_holds
