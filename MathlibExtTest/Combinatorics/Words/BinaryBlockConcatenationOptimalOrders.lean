/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryBlockConcatenationOptimalOrders
public meta import MathlibExt.Combinatorics.Words.BinaryBlockConcatenationOptimalOrders

import Mathlib.Tactic
open JoinKey
-- The one-bit block 1 precedes 10, although its raw value is smaller.
example :
    score (fun b : Bool => if b then 4 else 2) (fun b => if b then 2 else 1)
      [false,true] 0=3/4 := by
  norm_num [score]

-- Omitting each block in turn gives distinct mixed-width observations.
example : score (fun b : Bool => if b then 4 else 2) (fun b => if b then 2 else 1) [true,true] 0=
    5/8 := by norm_num [score]
