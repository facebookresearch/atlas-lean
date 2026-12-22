/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.ReversibleBiInfinite

open ControlTheory

private def translate (a : Int) : Int ≃ Int where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by
    change x + a - a = x
    omega
  right_inv x := by
    change x - a + a = x
    omega

private def amounts (t : Int) : Int :=
  if t = -2 then 5 else if t = -1 then 3 else if t = 0 then 2 else 4

-- Negative time uses the amount at that time; the amounts on either side of zero differ.
example : twoSidedTrajectory translate 10 amounts (-2) = 2 ∧
    twoSidedTrajectory translate 10 amounts (-1) = 7 := ⟨rfl, rfl⟩

example : twoSidedTrajectory translate 10 amounts 1 = 12 := by
  rw [show (1 : Int) = 0 + 1 from rfl, twoSidedTrajectory_succ, twoSidedTrajectory_zero]
  rfl

-- Any run with the same anchor and update must already take the computed negative value.
example (run : Int → Int) (h₀ : run 0 = 10)
    (step : ∀ t : Int, run (t + 1) = translate (amounts t) (run t)) : run (-1) = 7 := by
  rw [(twoSidedTrajectory_iff translate 10 amounts run).mp ⟨h₀, step⟩]
  rfl
