/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.MinimalAbsentSubsequenceBlocks
public meta import MathlibExt.Combinatorics.Words.MinimalAbsentSubsequenceBlocks

open AbsentBlocks
#guard check [true,true] [false,true,false]
#guard !check [true,false] [false,true,false]
#guard check [false,false,false] [false,true,false]
#guard !check [true,true,true] [false,true,false]
example : ¬[false,false,false].Sublist [false,true,false] ∧
    ∀ s,s.Sublist [false,false,false] → s≠[false,false,false] → s.Sublist [false,true,false] :=
  ((minimal [false,false,false] [false,true,false]).1).1 (by decide)
#guard check [true] ([] : List Bool)
