/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BinarySortMerge
public meta import MathlibExt.Combinatorics.Words.BinarySortMerge

open BitMerge
#guard merge [true,false] [true,false] == [true,false,true,false]
#guard merge (sort [true,false]) (sort [true,false]) == [false,false,true,true]
#guard merge [true] [false,false,true] == [false,false,true,true]
#guard merge ([] : List Bool) [true,false] == [true,false]
example (x y : List Bool) : merge (sort x) (sort y) = sort (x ++ y) := (fusion x y).1
