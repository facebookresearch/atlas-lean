/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.AdditiveVariationOfConstants

open ControlTheory

private def advance (t : Nat) : Nat →+ Nat where
  toFun x := (t + 1) * x
  map_zero' := Nat.mul_zero _
  map_add' := Nat.mul_add _

private def force (t u : Nat) : Nat := t + u
private def input (t : Nat) : Nat := t

-- Starting at absolute time two applies the multiply-by-three map, then multiply-by-four.
example : additivePropagator advance 2 2 1 = 12 := rfl

private def moveRight : (Nat × Nat) →+ (Nat × Nat) where
  toFun x := (0, x.1)
  map_zero' := rfl
  map_add' _ _ := rfl

private def moveLeft : (Nat × Nat) →+ (Nat × Nat) where
  toFun x := (x.2, 0)
  map_zero' := rfl
  map_add' _ _ := rfl

-- These maps do not commute: reversing the order would instead give `(0, 7)`.
example : additivePropagator (fun t => if t = 2 then moveRight else moveLeft) 2 2 (5, 7) =
    (5, 0) := rfl

-- The first forcing term is propagated once; the last forcing term is not propagated at all.
private theorem forcedSum : additivePropagator advance 2 2 1 +
    ∑ j ∈ Finset.range 2, additivePropagator advance (2 + (j + 1)) (2 - (j + 1))
      (force (2 + j) (input (2 + j))) = 34 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  rfl

example : (trajectory (additiveClockSystem advance force) (2, 1) (fun j => input (2 + j)) 2).2 =
    34 := (trajectory_additiveClockSystem advance force input 2 2 1).trans forcedSum
