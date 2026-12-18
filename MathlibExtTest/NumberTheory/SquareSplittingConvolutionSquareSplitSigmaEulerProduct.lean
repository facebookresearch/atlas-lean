/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitSigmaEulerProduct

/-! # Values of the square-splitting divisor sum at the first square and cube of two -/

open MetaMathlibExt

private noncomputable abbrev weight (α : ℂ) (n : ℕ) : ℂ :=
  (∑ d ∈ (squareSplitU n).divisors, (d : ℂ) ^ α) *
    ∑ d ∈ (squareSplitV n).divisors, (d : ℂ) ^ (2 * α)

example : weight 1 4 = 5 ∧ weight 1 8 = 15 := by
  obtain ⟨he, ho⟩ := (squareSplitSigma_multiplicative_eulerProduct 1).2.2.1 2 Nat.prime_two 1
  constructor
  · refine he.trans ?_
    norm_num [Finset.sum_range_succ, Complex.cpow_ofNat]
  · refine ho.trans ?_
    norm_num [Finset.sum_range_succ, Complex.cpow_ofNat]

example : weight 0 4 = 2 ∧ weight 0 8 = 4 := by
  obtain ⟨he, ho⟩ := (squareSplitSigma_multiplicative_eulerProduct 0).2.2.1 2 Nat.prime_two 1
  constructor
  · refine he.trans ?_
    norm_num [Finset.sum_range_succ]
  · refine ho.trans ?_
    norm_num [Finset.sum_range_succ]
