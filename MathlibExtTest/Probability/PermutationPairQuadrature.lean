/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PermutationPairQuadrature
import Mathlib.Tactic

/-! # Integrating a square table along a random matching

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp. 68–69. Vadhan gives an independent oracle-average estimator and later a pairwise-independent bound. Exact variance for sampling by a permutation is derived here. -/

open MathlibExt.Probability.PermutationPairQuadrature Finset
namespace PermutationPairQuadratureTest
-- A checkerboard interaction on two sites has matching averages +1 and -1. In contrast,
-- a row-only or column-only table has identical averages for both matchings.
private def v (i j : Bool) : ℝ := if i=j then 1 else -1
example : (∑ σ : Equiv.Perm Bool, ((∑ i, v i (σ i))/2)^2) / 2 = 1 := by
  have H := risk 0 (fun _ : Bool ↦ 0) (fun _ : Bool ↦ 0) v (by simp) (by simp) (by simp)
    (fun i ↦ by cases i <;> norm_num [v,Fintype.sum_bool])
    (fun j ↦ by cases j <;> norm_num [v,Fintype.sum_bool])
  have e := H.2; norm_num [Fintype.card_perm,Fintype.sum_bool,v] at e ⊢; exact e
end PermutationPairQuadratureTest
