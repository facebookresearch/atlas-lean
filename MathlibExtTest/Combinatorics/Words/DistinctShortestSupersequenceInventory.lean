/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DistinctShortestSupersequenceInventory
public meta import MathlibExt.Combinatorics.Words.DistinctShortestSupersequenceInventory

open ShortMerge
#guard count 3 [true,false] [false,true] == 2
#guard count 2 [true,true] [true] == 1
#guard count 0 ([] : List Nat) [] == 1
#guard optLen [true,false] [false,true] == 3
#guard (candidates [true,false] [false,true]).filter (fun s => s.length=3) ==
  {[true,false,true],[false,true,false]}
