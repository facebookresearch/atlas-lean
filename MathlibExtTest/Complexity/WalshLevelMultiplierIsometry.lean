/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshLevelMultiplierIsometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (a : ℕ → ℝ) (h0 : a 0 = 0) :
    ¬ (∀ f : BoolCube n → ℝ, (𝔼 x,(∑ S,a S.card*boolFourierCoeff n f S*cubeChi n S x)^2)=
      𝔼 x,f x^2) := by
  intro h; have e := ((walsh_level_multiplier_isometry n).2.2 a).mp h 0 (Nat.zero_le n)
  norm_num [h0] at e
