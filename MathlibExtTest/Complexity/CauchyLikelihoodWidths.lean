/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CauchyLikelihoodWidths
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m x : ℝ) :
    let k := fun a b y : ℝ => b/((y-a)^2+b^2)
    (2<k (m+1) 1 x/k (m-1) 1 x ↔ (x-m-3)^2<7) ∧
      (2<k (m+2) 5 x/k (m-2) 5 x ↔ (x-m-6)^2<7) ∧
      (k (m+1) 1 x/k (m-1) 1 x≤6 ∧ k (m+2) 5 x/k (m-2) 5 x≤6) := by
  intro k; dsimp only [k]; constructor
  · field_simp; constructor <;> intro h <;> linarith only [h]
  constructor
  · field_simp; constructor <;> intro h <;> linarith only [h]
  · constructor <;> field_simp <;>
      nlinarith only [sq_nonneg (5*(x-m)-7),sq_nonneg (5*(x-m)-14)]
