/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PairedStarParseFibers
public meta import MathlibExt.Combinatorics.Words.PairedStarParseFibers

open PairStar
#guard group [none,some 2,none,some 0,none] == ([(1,2),(1,0)],1)
#guard ungroup [(1,2),(1,0)] 1 == [none,some 2,none,some 0,none]
example : Nat.card (Layout [3,1]) = 8 := (ambiguity [3,1] 5).1
