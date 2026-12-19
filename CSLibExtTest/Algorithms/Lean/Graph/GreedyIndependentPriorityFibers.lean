/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.GreedyIndependentPriorityFibers
public meta import CSLibExt.Algorithms.Lean.Graph.GreedyIndependentPriorityFibers

open GreedyPack
private def path (a b : Nat) := decide (a+1=b ∨ b+1=a)
#guard scan path ∅ [0,1,2] == {0,2}
#guard scan path ∅ [1,2,0] == {1}
#guard ways path {0,2} 3 ∅ {0,1,2} == 4
#guard ways path {1} 3 ∅ {0,1,2} == 2
#guard ways path ∅ 0 ∅ ∅ == 1
