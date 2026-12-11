/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FirstMissingSubsetTotal
public meta import MathlibExt.Complexity.FirstMissingSubsetTotal

open SubsetGap
#guard scan 1 [0,1,1,3,7] == 6
#guard scan 1 [1,2,4,8] == 16
#guard scan 1 [2,3] == 1
