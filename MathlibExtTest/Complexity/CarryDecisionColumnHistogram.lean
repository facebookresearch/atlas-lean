/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.CarryDecisionColumnHistogram
public meta import MathlibExt.Complexity.CarryDecisionColumnHistogram

open CarryColumn
#guard find [(true,false),(true,true),(false,false)] == (1,some true)
#guard find [(false,true),(true,false)] == (2,none)
#guard ((blocks 3).filter (fun x => find x==(1,some false))).length == 8
#guard (blocks 2).length == 16
example : [(true, false), (false, false)] ∈ blocks 2 := (mem_blocks_iff 2 _).2 rfl
example : (blocks 3).Nodup := nodup_blocks 3
example : (blocks 3).length = 64 := length_blocks 3
