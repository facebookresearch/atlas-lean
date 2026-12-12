/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ThreeLetterSubsequencePackingCuts
public meta import MathlibExt.Combinatorics.Words.ThreeLetterSubsequencePackingCuts

open TriplePack
#guard ([0,0,1,2,1,2] : List Nat).foldl step (0,0,0) == (2,2,2)
#guard ([2,1,0,2,1] : List Nat).foldl step (0,0,0) == (1,1,0)
#guard ([0,1,1,0,2,2] : List Nat).foldl step (0,0,0) == (2,1,1)
example : ∃ a b,Plan [0,0,1,2,1,2] a b 2 := (cuts [0,0,1,2,1,2]).1.1
