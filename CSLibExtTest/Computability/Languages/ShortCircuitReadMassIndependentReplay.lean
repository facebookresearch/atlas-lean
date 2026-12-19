/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ShortCircuitReadMassIndependentReplay
public meta import CSLibExt.Computability.Languages.ShortCircuitReadMassIndependentReplay

import Mathlib.Tactic
open ReadMass
-- Perfectly correlated fair bits reach the second AND input and succeed half the time.
-- An independent replay needs a fair first bit and an always-true second bit, not two fair bits.
example : replay (.fork true .tip .tip) (fun u => if u=[true] then 1/2 else 1)
    (fun u => if u=[false] then 1/2 else 1) (1/2) := by norm_num [replay,truth]
example : truth (.fork true .tip .tip) (fun _ => 1/2) = 1/4 := by norm_num [truth]
