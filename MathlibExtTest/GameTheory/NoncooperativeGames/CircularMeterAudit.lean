/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CircularMeterAudit
import Mathlib.Tactic

open MathlibExt.GameTheory.CircularMeterAudit

example : gain (fun _ => 1 / 4) 2 2=1 := by norm_num [gain, Finset.sum_range_succ]
