/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PeriodicExitRight
import Mathlib.Tactic

open MathlibExt.GameTheory.PeriodicExitRight

example : payout 1 (1 / 2) (fun _ => 1) (fun _ => 6) 1 0=4 := by norm_num [payout]
