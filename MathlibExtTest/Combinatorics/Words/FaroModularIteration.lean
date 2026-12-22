/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.FaroModularIteration
public meta import MathlibExt.Combinatorics.Words.FaroModularIteration

open FaroAddress
#guard List.interleave [0,1,2,3] [4,5,6,7] == [0,4,1,5,2,6,3,7]
#guard [1,2,4].map (dest 4) == [2,4,1]
#guard dest 4 7 == 7
