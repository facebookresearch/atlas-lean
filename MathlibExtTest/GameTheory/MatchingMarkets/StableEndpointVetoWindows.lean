/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.StableEndpointVetoWindows
import Mathlib.Tactic

open MathlibExt.GameTheory.StableEndpointVetoWindows

example : certain (fun _ : Unit => 1 / 4) (fun _ => 2 / 3) ((), 0) ((), 2)=(2 / 3, 3 / 4) := by
  norm_num [certain]
