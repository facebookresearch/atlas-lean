/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshCoordinateRegistration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (δ : ℝ) (hd : 0 < δ)
    (sep : ∀ i j : Fin n, i ≠ j → δ ≤ |boolFourierCoeff n f {i}-boolFourierCoeff n f {j}|)
    (π : Equiv.Perm (Fin n)) (inv : ∀ x, f (x ∘ π) = f x) : π = Equiv.refl _ := by
  apply (walsh_coordinate_registration f f δ hd sep).2.2 π (Equiv.refl _)
  · simp only [inv,sub_self,zero_pow (by decide : 2≠0),Fintype.expect_const]; positivity
  · simp; positivity
