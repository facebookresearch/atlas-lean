/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VarianceAbsoluteDeviationRigidity
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p x : I → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (j : I) (pj : 0 < p j) (left : -1 < x j)
    (right : x j < 1) (neq : x j ≠ ∑ i, p i * x i) :
    (∑ i, p i * (x i - ∑ l, p l*x l)^2) < ∑ i, p i * |x i - ∑ l,p l*x l| := by
  have b := variance_absolute_deviation_rigidity p x hp mass hx
  refine lt_of_le_of_ne b.2.1 fun eq => ?_
  rcases b.2.2.1.mp eq.symm j pj with h|h|h
  · exact left.ne' h
  · exact neq h
  · exact right.ne h
