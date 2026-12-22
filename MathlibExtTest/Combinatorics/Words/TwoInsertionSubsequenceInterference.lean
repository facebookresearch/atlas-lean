/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TwoInsertionSubsequenceInterference
public meta import MathlibExt.Combinatorics.Words.TwoInsertionSubsequenceInterference

open InsertCross
#guard sweep [0,0,0] (fun p => if p=[] then 1 else 0) [0,0] == 3
