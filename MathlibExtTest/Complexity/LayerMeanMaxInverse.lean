/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LayerMeanMaxInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b : ℝ) :
    (∑ S∈(range 2).powersetCard 1,(if S.sup id = 0 then a else b)) = a+b := by
  let f := fun j : ℕ => if j=0 then a else b
  have h := (layer_mean_max_inverse 2 f f).1 0 (by decide)
  simpa [f, sum_range_succ] using h

example (f : ℕ → ℝ) :
    (∑ S∈(range 3).powersetCard 2, f (S.sup id)) = f 1 + 2*f 2 := by
  have h := (layer_mean_max_inverse 3 f f).1 1 (by decide)
  norm_num [sum_range_succ, Nat.choose] at h
  linarith only [h]
