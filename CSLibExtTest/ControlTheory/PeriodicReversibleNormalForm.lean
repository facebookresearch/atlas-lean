/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.PeriodicReversibleNormalForm

open ControlTheory.PeriodicReversible

private def shift : Int ≃ Int where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by
    change x + 1 - 1 = x
    omega
  right_inv x := by
    change x - 1 + 1 = x
    omega

private def negateInt : Int ≃ Int where
  toFun x := -x
  invFun x := -x
  left_inv x := by
    change -(-x) = x
    omega
  right_inv x := by
    change -(-x) = x
    omega

private def schedule (i : Fin 2) : Int ≃ Int := if i.val = 0 then shift else negateInt

-- The schedule shifts before negating: reversing the order would give -9, not -11.
example : periodEquiv schedule 10 = -11 := rfl

-- The first step changes the original state but not its normalized coordinate.
example : normalize schedule (phaseStep schedule (0, 10)) = (1, 10) := rfl

-- Decoding a wrap step applies the ordered period composite and returns to phase zero.
example : (normalize schedule).symm (normalStep schedule (1, 10)) = (0, -11) := by
  rw [denormalize_normalStep]
  rfl

-- If the period has one phase, every step is a wrap step.
example : normalStep (fun _ : Fin 1 => shift) (0, 10) = (0, 11) := rfl
