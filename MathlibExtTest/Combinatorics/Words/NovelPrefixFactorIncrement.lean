/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.NovelPrefixFactorIncrement
public meta import MathlibExt.Combinatorics.Words.NovelPrefixFactorIncrement

open NewFactors
#guard overlap false [true,true] == 0
#guard overlap true [false,true,false] == 2
#guard (factors [true,true,true]).card == 4
