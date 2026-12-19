/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.AnchoredSubsequenceCoordinateWindow
public meta import MathlibExt.Combinatorics.Words.AnchoredSubsequenceCoordinateWindow

open AnchoredEmbedding
#guard positions [0] 1 [2] [1,0,1,1,2,1] == [2,3]
#guard positions [0] 1 [2] [0,1,2] == [1]
#guard positions [0] 1 [2] [2,1,0] == []
