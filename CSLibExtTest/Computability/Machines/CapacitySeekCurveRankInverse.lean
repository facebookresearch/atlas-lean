/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CapacitySeekCurveRankInverse
public meta import CSLibExt.Computability.Machines.CapacitySeekCurveRankInverse

open SeekRanks
#guard (List.range 5).map (decode 5 (bill 5 (fun i => (8-i:ℤ)))) == [8,7,6,5,4]
