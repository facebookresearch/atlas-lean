/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryWindowSumFiberInversion
public meta import MathlibExt.Combinatorics.Words.BinaryWindowSumFiberInversion

open WindowBits
private def spikes (i : Nat) : Int := if i=1 ∨ i=4 then 1 else 0
#guard report 3 spikes 0 == 1
#guard report 3 spikes 2 == 1
#guard shift 3 (report 3 spikes) 4 == 0
