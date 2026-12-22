/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.FivePortEvenClockBlindGains
public meta import CSLibExt.Computability.Automata.FivePortEvenClockBlindGains

import Mathlib.Tactic
open PortClock
example : probe 2 3 (1/2) (1/4)=4 := by norm_num [probe]
example : probe 1 1 (1/4) (1/4) < probe 1 1 (1/2) (1/8) := by norm_num [probe]
