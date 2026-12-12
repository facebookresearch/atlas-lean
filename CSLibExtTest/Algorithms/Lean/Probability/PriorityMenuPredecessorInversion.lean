/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PriorityMenuPredecessorInversion
public meta import CSLibExt.Algorithms.Lean.Probability.PriorityMenuPredecessorInversion

open MenuRank
#guard wins 2 {0,1} [1,0,2,3]
#guard !wins 2 {1} [1,0,2,3]
#guard before 2 [1,0,2,3] == {0,1}
