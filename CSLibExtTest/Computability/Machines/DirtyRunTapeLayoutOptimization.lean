/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.DirtyRunTapeLayoutOptimization
public meta import CSLibExt.Computability.Machines.DirtyRunTapeLayoutOptimization

open FlushLayout
#guard runs ({0,2} : Finset Nat) none [0,1,2] == 2
#guard runs ({0,2} : Finset Nat) none [1,0,2] == 1
#guard best [{0,2},{1,2}] 3 none {0,1,2} == 2
