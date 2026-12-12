/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.MajorityTapeFreezeHorizon
public meta import CSLibExt.Computability.Machines.MajorityTapeFreezeHorizon

open TapeFreeze
#guard !tick (fun i => decide (i=0)) 0
#guard tick (fun i => decide (i=0 ∨ i=1)) 0
