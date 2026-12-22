/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OneHoleParseRankTransfer
public meta import CSLibExt.Computability.Languages.OneHoleParseRankTransfer

open HoleRank
#guard (List.range 6).map (eval [1,2,3]) == [3,4,4,4,4,5]

#guard (List.range 8).map (eval [2,0]) == (List.range 8).map (eval [2])
