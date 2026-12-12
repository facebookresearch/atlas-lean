/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.NeighborPrefixIsolationCost
public meta import MathlibExt.Combinatorics.Words.NeighborPrefixIsolationCost

open PrefixNeighbors
#guard pre 4 2 11 == 2
#guard pre 4 5 11 == 11
example : Alone (fun i : Fin 3 => [0,1,8][i.val]'(by simp)) 4 1 2 := by unfold Alone; decide
