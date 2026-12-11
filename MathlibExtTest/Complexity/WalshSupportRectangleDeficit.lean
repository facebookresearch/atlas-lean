/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshSupportRectangleDeficit
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (A : Finset (BoolCube n))
    (B : Finset (Finset (Fin n))) (h : ∀ x, x ∉ A → f x = 0)
    (capture : (∑ S ∈ B, boolFourierCoeff n f S ^ 2) = 𝔼 x, f x ^ 2)
    (energy : 0 < 𝔼 x, f x ^ 2) : (2 : ℝ) ^ n ≤ A.card * B.card :=
  (walsh_support_rectangle_deficit f A B h).2.2.2 capture energy
