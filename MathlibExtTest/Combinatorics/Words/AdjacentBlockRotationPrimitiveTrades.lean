/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AdjacentBlockRotationPrimitiveTrades
public meta import MathlibExt.Combinatorics.Words.AdjacentBlockRotationPrimitiveTrades

open BlockTrade

example : cross 0 2 4 0 3 = 1 := by decide
example : cross 1 2 4 0 3 = 0 := by decide
example : reading (n := 3) (fun _ => 1) (fun _ => 0) 0 1 0 4 = 1 := by decide
example : reading (n := 3) (fun _ => 0) (fun _ => 1) 1 0 0 4 = 1 := by decide
