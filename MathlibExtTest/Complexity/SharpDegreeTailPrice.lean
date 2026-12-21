/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharpDegreeTailPrice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example : ¬ ∀ f : BoolCube 3 → ℝ,
    (∑ S : Finset (Fin 3) with 2 ≤ S.card,boolFourierCoeff 3 f S^2) ≤
      (𝔼 x,f x^2)-boolNoiseStab (1/2) f := by
  intro h
  have v := (sharp_degree_tail_price (n := 3) 2 (by decide) (by decide) (1/2)
    ⟨by norm_num,by norm_num⟩).2.2 1
  have := v.mp (by simpa using h); norm_num at this
