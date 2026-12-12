/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DoubleOneQuotient
public meta import CSLibExt.Computability.Automata.DoubleOneQuotient

open DoubleOne
#guard machine.eval [true,true,false] == (true,5)
#guard machine.eval [false,true,false] == (false,5)
#guard machine.eval [] == (false,0)
#guard machine.eval [true,false,true] == (false,4)
example : ∀ w : List Bool, machine.eval w ≠ (false,6) := by
  intro w h
  have bad := (quotient.1 (false,6)).1 ⟨w,h⟩
  exact bad rfl
