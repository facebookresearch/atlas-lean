/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.AlternatingTurnWindowTravelSpectrum
public meta import CSLibExt.Computability.Machines.AlternatingTurnWindowTravelSpectrum

open TurnQuota
#guard pack (fun i => if i=1 then 7 else 5) 3 == 10
-- With fixed endpoints, the two interior leg quotas share a turn: the lower sum is four, not seven.
#guard pack (fun i => if i=1 then 3 else if i=2 then 4 else 0) 4 == 4
