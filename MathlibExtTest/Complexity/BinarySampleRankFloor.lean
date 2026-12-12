/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BinarySampleRankFloor
public meta import MathlibExt.Complexity.BinarySampleRankFloor

import Mathlib.Tactic
open SampleRank
example : rate 2 = 3/8 := by norm_num [rate]
example : rate 3 = 21/64 := by norm_num [rate]
example := success 0
