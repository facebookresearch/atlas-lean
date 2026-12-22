/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.ShortestUniversalTapeOverwrites
public meta import CSLibExt.Computability.Machines.ShortestUniversalTapeOverwrites

open WriteBasis
#guard keep [(0,true),(1,false),(0,false)] == [(1,false),(0,false)]
#guard last [(0,true),(1,false),(0,false)] 3 == none
#guard keep ([] : List (Bool × Bool)) == []
