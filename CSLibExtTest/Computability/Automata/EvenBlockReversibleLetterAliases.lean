/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.EvenBlockReversibleLetterAliases
public meta import CSLibExt.Computability.Automata.EvenBlockReversibleLetterAliases

import Mathlib.Logic.Equiv.Basic
open BlockAlias
private def letter (b : Bool) := if b then Equiv.swap true false else Equiv.refl Bool
#guard run letter [true,true] false == false && run letter [true] false == true
private def rival (b : Bool) := letter (!b)
example (a b x : Bool) : rival b (rival a x)=letter b (letter a x) := by
  cases a <;> cases b <;> cases x <;> decide
#guard run letter [false] true != run rival [false] true
