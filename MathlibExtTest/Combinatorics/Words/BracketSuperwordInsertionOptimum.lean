/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BracketSuperwordInsertionOptimum
public meta import MathlibExt.Combinatorics.Words.BracketSuperwordInsertionOptimum

open BracketPatch
#guard debt [true,false,true,false,false] == (1,2)
#guard read 0 [true,false] == none
#guard read 0 [false,true,false,true] == some 0
