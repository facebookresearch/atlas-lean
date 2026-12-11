/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.ShortSquareExtensionRoots
public meta import MathlibExt.Combinatorics.Words.ShortSquareExtensionRoots

open SquareTail
#guard finish [0,1,0] == [1]
#guard finish [0,1,0,1] == []
#guard finish [0,1,2] == [0,1,2]
#guard finish ([] : List Bool) == []
