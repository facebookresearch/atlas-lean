/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.PrefixBinarySquareRegisters
public meta import CSLibExt.Computability.Machines.PrefixBinarySquareRegisters

open PrefixSquare
#guard value (([true,false,true].foldl push ([],[])).2) == 25
#guard ([false,true].foldl push ([],[])).2 == [true,false,false,false]
#guard (List.foldl push ([],[]) []).2 == []
