/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackFrontierPruning
public meta import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackFrontierPruning

open KnapsackPareto
#guard prune [(2,3),(3,2),(2,3),(4,7)] == [(2,3),(4,7)]
#guard (frontier [(0,2),(2,1)]).contains (2,3)
#guard !(frontier [(0,2),(2,1)]).contains (2,1)
