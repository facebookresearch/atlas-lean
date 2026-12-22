/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.StableBufferHoleCompaction
public meta import CSLibExt.Computability.Machines.StableBufferHoleCompaction

open HolePacking
#guard debt [none,some 1,none,some 2] == 3
#guard debt [some 0,some 0,none] == 0
#guard debt ([none,none] : List (Option Bool)) == 0
