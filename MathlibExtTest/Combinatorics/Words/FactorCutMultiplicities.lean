/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.FactorCutMultiplicities
public meta import MathlibExt.Combinatorics.Words.FactorCutMultiplicities

open FactorCuts
#guard count [0,0] [0,0,0,0] == 3
#guard crossing [0,0,0] [0,0] [0,0] == 2
#guard crossing [0,1] [0,1] [0,1] == 0
#guard crossing [1] [1] [1] == 0
example := split_count [true,true,true] [true,true] [true,true]
