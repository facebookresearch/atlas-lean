/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SimultaneousPrefixSeedMatching
public meta import CSLibExt.Algorithms.Lean.Probability.SimultaneousPrefixSeedMatching

open PrefixMatch
private def paths (i : Bool) := [true,i]
#guard (bucket paths 1 [true]).card == 2
#guard (bucket paths 2 [true,false]).card == 1
#guard (bucket paths 2 [false,true]).card == 0
