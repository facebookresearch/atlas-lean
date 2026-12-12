/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryBlockReversalSortingBudget
public meta import MathlibExt.Combinatorics.Words.BinaryBlockReversalSortingBudget

open ReverseRuns
#guard dips false [true,true,false,false] == 1
#guard dips false [true,false,true,false] == 2
