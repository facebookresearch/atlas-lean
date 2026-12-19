/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoEndedTapeTimingGauge
public meta import CSLibExt.Computability.Machines.TwoEndedTapeTimingGauge

open SeekGauge
#guard time (fun i : Int => i) (fun _ => 4) (fun _ => 2) (-3) 5 == 14
#guard time (fun i : Int => i) (fun _ => 4) (fun _ => 2) 5 5 == 6
