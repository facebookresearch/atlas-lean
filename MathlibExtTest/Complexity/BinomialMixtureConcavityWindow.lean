/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinomialMixtureConcavityWindow
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w r : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, r i ∈ Set.Icc (1:ℝ) 6) :
    let f := fun j => ((4:ℕ).choose j:ℝ)*(∑ i,w i*r i^j)
    let g := fun j => ((4:ℕ).choose j:ℝ)*((1:ℝ)^j/1^2+7^j/7^2)
    f 1*f 3≤f 2^2 ∧ g 2^2<g 1*g 3 := by
  intro f g; constructor
  · exact (binomial_mixture_concavity_window 4 1 1 6 (by norm_num) (by norm_num) w r hw h).1
        (by norm_num [Nat.choose])
  · norm_num [g,Nat.choose]
