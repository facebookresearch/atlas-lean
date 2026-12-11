/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BernoulliThirdMomentRange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Finset

example : ∃ (k : ℕ) (p u : Fin k → ℝ),
    (∀ i, 0 ≤ p i ∧ u i ∈ Set.Icc (0:ℝ) 1) ∧ (∑ i,p i)=1 ∧
      (∑ i,p i*u i)=1/2 ∧ (∑ i,p i*u i^2)=1/3 ∧ (∑ i,p i*u i^3)=1/4 := by
  apply (bernoulli_third_moment_range (1/2) (1/3) (1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1.mpr
  constructor <;> norm_num
