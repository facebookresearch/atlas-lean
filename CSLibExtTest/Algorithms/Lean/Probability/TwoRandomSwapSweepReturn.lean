/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.TwoRandomSwapSweepReturn
public meta import CSLibExt.Algorithms.Lean.Probability.TwoRandomSwapSweepReturn

open SweepReturn
#guard pass [true,true] [0,1,2] == [1,2,0]
#guard pass [true,true] (pass [true,true] [0,1,2]) != [0,1,2]
#guard count (List.replicate 3 (fun _ => 1,fun _ => 1)) false == 5
#guard pass [true,false,true] (pass [true,false,true] [0,1,2,3]) == [0,1,2,3]
#guard count [(fun b => if b then 3 else 2,fun b => if b then 7 else 5)] false == 31
#guard count [] false == 1
