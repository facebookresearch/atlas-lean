/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.SuffixRankAlphabetMinimum
public meta import MathlibExt.Combinatorics.Words.SuffixRankAlphabetMinimum

open TailRanks
#guard suffix 3 (fun i => if i=1 then 2 else 1) 1 == [2,1]
#guard rises (fun q => if q=1 then 2 else 0) 2 == 1
