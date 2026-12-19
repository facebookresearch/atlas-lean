/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BinaryControlledTwiddles
public meta import MathlibExt.Complexity.BinaryControlledTwiddles

import Mathlib.Tactic
open TwiddleBits
example : factor true (-1) [true,false,true] = -1 := by norm_num [factor]
example : factor false Complex.I [true,true] = 1 := (butterfly _ _ 0 0 false 3).1
example := butterfly Complex.I [false,true] 1 Complex.I true 4
