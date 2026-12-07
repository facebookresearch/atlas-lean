/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.TransformationWreathProduct
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Nat.Defs

open Cslib.TransformationWreathProduct

private def natInclusion : ℕ →ₙ* ℕ where
  toFun n := n
  map_mul' _ _ := rfl

private def powers : EndomorphismAction ℕ ℕ where
  act n a := a ^ n
  one_act := pow_one
  mul_act m n a := by rw [← pow_mul, Nat.mul_comm m n]
  act_mul n a b := mul_pow a b n

-- The second factor is twisted by the first factor's exponent before multiplying.
example :
    let x : SemidirectProduct natInclusion powers := ⟨2, 3⟩
    let y : SemidirectProduct natInclusion powers := ⟨5, 7⟩
    let e := semidirectToWreath natInclusion powers
    (x * y).base = 250 ∧ (e (x * y)).top = 21 ∧
      (e (x * y)).base 2 = 62500 ∧ (e x * e y).base 2 = 62500 := by
  decide

private def natRegular : TransformationSemigroup ℕ ℕ :=
  rightRegular natInclusion (fun _ _ h ↦ h)

-- Starting at q=5, the second base function reads the shifted q=10, not 5.
example :
    let u : WreathProduct ℕ natRegular.toRightAction := ⟨fun q ↦ q + 1, 2⟩
    let v : WreathProduct ℕ natRegular.toRightAction := ⟨fun q ↦ q + 4, 3⟩
    (natRegular.wreath natRegular).act (2, 5) (u * v) = (168, 30) := by
  decide

-- Evaluation at the adjoined identity recovers the base, and the top is unchanged.
example (ρ : EndomorphismAction (WithOne ℕ) ℕ) :
    Function.Injective (semidirectToWreath (withOneInclusion ℕ) ρ) :=
  semidirectToWreath_injective (withOneInclusion ℕ) ρ
