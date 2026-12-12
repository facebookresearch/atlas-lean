/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FourBitFactor
public meta import CSLibExt.Computability.Automata.FourBitFactor

open FourBitFactor

#guard machine.eval [true,false,true,true] == 4
#guard machine.eval [true,false,true,false,true,true] == 4
#guard machine.eval [true,false,true,false] == 2
#guard machine.eval [true,true,true,false,true] == 3
#guard machine.eval [true,false,true,true,false,false] == 4
example (w : List Bool) (h : w ∈ machine.accepts) :
    ∃ a b : List Bool, w = a ++ [true,false,true,true] ++ b := (accepts_iff w).1 h
