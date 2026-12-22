/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FiveParityResiduals
public meta import CSLibExt.Computability.Automata.FiveParityResiduals

open FiveParity
#guard update (row 0) true == row 2
#guard update (row 2) false == row 3
#guard update (row 3) true == row 4
#guard machine.eval [true,false,true,false] == 1
#guard (row 2).card == 5
example : [true,false,true] ∈ machine.accepts := classification.2.2.2 _ |>.2 (by decide)
