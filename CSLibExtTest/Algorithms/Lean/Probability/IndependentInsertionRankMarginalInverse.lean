/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.IndependentInsertionRankMarginalInverse
public meta import CSLibExt.Algorithms.Lean.Probability.IndependentInsertionRankMarginalInverse

open InsertLaw
#guard below (fun _ j => if j.val=0 then 1 else 0) 3 0 2 == 0
#guard below (fun _ j => if j.val=0 then 1 else 0) 3 1 2 == 1
