/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DualRadix
public meta import CSLibExt.Computability.Automata.DualRadix

open DualRadix
#guard machine.eval [false] == 0
#guard machine.eval [true,true] == 0
#guard machine.eval [true,false] == 11
#guard machine.eval [false,true,false,true] == 2
example : [true,true] ∈ machine.accepts := (criterion _).2 (by decide)
example : [true,true,true] ∉ machine.accepts := by rw [criterion]; decide
