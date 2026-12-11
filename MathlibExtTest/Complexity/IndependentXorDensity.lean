/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IndependentXorDensity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p q : BoolCube n → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (mp : (𝔼 x, p x) = 1) (mq : (𝔼 y, q y) = 1) (S : Finset (Fin n)) :=
  (independent_xor_density p q hp hq mp mq).2.2 (cubeChi n S)
