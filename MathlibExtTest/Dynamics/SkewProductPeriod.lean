/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SkewProductPeriod

open Function

private def increments (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then Equiv.swap 1 2 else Equiv.swap 0 1

private theorem baseReturns : IsPeriodicPt Bool.not 2 false := rfl

-- Left multiplication places the second transposition after the first.
example : (skewOrbitProduct Bool.not increments 2 false) 0 = 2 := by decide

example : (increments false * increments true) 0 = 1 := by decide

-- One return of the base is not yet a return of the lifted point.
example : ¬ IsPeriodicPt (skewProductStep Bool.not increments) 2
    (false, (1 : Equiv.Perm (Fin 3))) := by
  intro returns
  have eq := (isPeriodicPt_skewProductStep_mul_iff Bool.not increments baseReturns 1
    (1 : Equiv.Perm (Fin 3))).mp returns
  have value := congrArg (fun e : Equiv.Perm (Fin 3) ↦ e 0) eq
  have different : (2 : Fin 3) ≠ 0 := by decide
  exact different value

-- Three returns of the base undo the three-cycle in the group coordinate.
example (a : Equiv.Perm (Fin 3)) :
    IsPeriodicPt (skewProductStep Bool.not increments) 6 (false, a) := by
  apply (isPeriodicPt_skewProductStep_mul_iff Bool.not increments baseReturns 3 a).mpr
  apply Equiv.ext
  intro i
  exact (show ∀ j : Fin 3, ((skewOrbitProduct Bool.not increments 2 false)^3) j = j by decide) i
