/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.TwoStarCutCensus
public meta import MathlibExt.Combinatorics.Words.TwoStarCutCensus

open StarCuts
#guard (splits [false,true,false]).length == 4
#guard draw false [2,0] == [true,true,false,false]
#guard draw true [0,1] == [true,false,true]
private def cuts (w : List Bool) := ((splits w).filter fun (x,y) =>
  x.getLast?.elim true (· == false) && y.getLast?.elim true (· == true)).length
#guard cuts [false,false,true] == 3
#guard cuts [false,true,false] == 1
#guard cuts [] == 1
