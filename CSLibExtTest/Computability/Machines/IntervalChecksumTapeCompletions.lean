/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.IntervalChecksumTapeCompletions
public meta import CSLibExt.Computability.Machines.IntervalChecksumTapeCompletions

import Mathlib.Data.ZMod.Basic

open TapeCheck
private def tape (i : Fin 3) : Int := i.val+1
#guard checksum tape 0 3 == 6
#guard checksum tape 3 1 == -5
#guard checksum tape 2 2 == 0
private abbrev observe (i j : Fin 3) := i=0 ∧ j=2
private def x (_ : Fin 2) : ZMod 2 := 0
private def y (_ : Fin 2) : ZMod 2 := 1
example : ∀ i j,observe i j → checksum x i j=checksum y i j := by decide
example : checksum x 0 1≠checksum y 0 1 := by decide
example : ¬Relation.EqvGen observe (0 : Fin 3) 1 := by
  intro conn
  have e : (Quotient.mk (Relation.EqvGen.setoid observe) 0)=Quotient.mk _ 1 := Quotient.sound conn
  have force := ((completions observe x).2.2 0 1).2 e
  have obs : ∀ i j,observe i j → checksum y i j=checksum x i j := by decide
  exact (by decide : checksum y 0 1≠checksum x 0 1) (force y obs)
