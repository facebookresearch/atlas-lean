/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductBiasInfluenceCeiling
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p : Fin n → ℝ) (f : BoolCube n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (sign : ∀ x, f x ^ 2 = 1) (pos : 0 < n) (sparse : ∀ i, p i = 1 / n) :
    (∑ i, p i * (1 - p i) * ∑ x : BoolCube n,
      (∏ j, if x j then p j else 1 - p j) * (f (flipCoord x i) - f x) ^ 2) ≤ 4 :=
  ((product_bias_influence_ceiling p hp f sign).2.2.2 pos sparse).2
