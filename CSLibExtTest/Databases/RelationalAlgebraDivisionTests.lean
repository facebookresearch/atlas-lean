/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebraDivision

/-!
# Tests for relational division

Statement pins, and a theater and movie example with attributes `0` (theater) and `1` (movie)
and Boolean values: theater `true` shows both movies and theater `false` shows only movie `true`.
Dividing by both movies leaves theater `true`; dividing by movie `true` alone leaves both
theaters: the divisor grows and the quotient strictly shrinks, so division is not monotone in the
divisor.
-/

@[expose] public section

namespace Cslib.Databases.RelationalAlgebraDivisionTests

open Cslib.Databases

/-- Pin: division in the named algebra. -/
theorem divide_eq_sdiff_pin {A D : Type*} [DecidableEq A] [DecidableEq D] [Fintype A]
    {S T : Finset A} {r : Finset (Tuple A D)} (s : Finset (Tuple A D)) (hr : IsOver S r) :
    divide S T r s =
      project (S \ T) r \ project (S \ T) (join (project (S \ T) r) s \ r) :=
  divide_eq_sdiff s hr

/-- Pin: monotone in the dividend. -/
theorem divide_mono_left_pin {A D : Type*} [DecidableEq A] [DecidableEq D] [Fintype A]
    {S T : Finset A} {r r' s : Finset (Tuple A D)} (h : r ⊆ r') :
    divide S T r s ⊆ divide S T r' s :=
  divide_mono_left h

/-- Pin: antitone in the divisor. -/
theorem divide_anti_right_pin {A D : Type*} [DecidableEq A] [DecidableEq D] [Fintype A]
    {S T : Finset A} {r s s' : Finset (Tuple A D)} (h : s ⊆ s') :
    divide S T r s' ⊆ divide S T r s :=
  divide_anti_right h

/-- The tuple with theater `x` (attribute `0`) and movie `y` (attribute `1`). -/
def tm (x y : Bool) : Tuple (Fin 2) Bool := fun i => if i = 0 then some x else some y

/-- The tuple with theater `x` only. -/
def th (x : Bool) : Tuple (Fin 2) Bool := fun i => if i = 0 then some x else none

/-- The tuple with movie `y` only. -/
def mv (y : Bool) : Tuple (Fin 2) Bool := fun i => if i = 1 then some y else none

/-- Theater `true` shows both movies; theater `false` shows only movie `true`. -/
def shows : Finset (Tuple (Fin 2) Bool) := {tm true true, tm true false, tm false true}

/-- Dividing by both movies leaves the theater that shows all of them. -/
example : divide {0, 1} {1} shows {mv true, mv false} = {th true} := by
  decide

/-- Dividing by movie `true` alone leaves both theaters. -/
example : divide {0, 1} {1} shows {mv true} = {th true, th false} := by
  decide

/-- Division is not monotone in the divisor: the larger divisor gives the smaller quotient. -/
example : ¬ divide {0, 1} {1} shows {mv true} ⊆
    divide {0, 1} {1} shows {mv true, mv false} := by
  decide

end Cslib.Databases.RelationalAlgebraDivisionTests
