/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.SeedOrderSuccessClockCensus
public meta import MathlibExt.Complexity.SeedOrderSuccessClockCensus

open SuccessClock
#guard before {1,3,4} 3 == 1
example : rings {1,3,4} 1 3 := by decide +revert
example : (((Finset.range 5).powersetCard 3).filter (fun s => rings s 1 2)).card=4 := by decide
example : (((Finset.range 5).powersetCard 3).filter (fun s => before s 2≤1)).card=7 := by decide
example : (((Finset.range 4).powersetCard 0).filter (fun s => rings s 0 1)).card=0 := by decide
