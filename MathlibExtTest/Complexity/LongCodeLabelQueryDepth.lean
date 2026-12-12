/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.LongCodeLabelQueryDepth
public meta import MathlibExt.Complexity.LongCodeLabelQueryDepth

open LabelQueries
#guard output (extract [1,0] []) [false,true] == [true,false]
#guard output (extract (List.range 3) []) [true,false,true] == [true,false,true]
#guard depth (extract [] []) == 0
