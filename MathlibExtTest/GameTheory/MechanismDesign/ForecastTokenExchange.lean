/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ForecastTokenExchange
import Mathlib.Tactic

open MathlibExt.GameTheory.ForecastTokenExchange

example : loss (fun _ : Bool => 3 / 2) (fun i => if i then 1 else 2) = 1 / 2 := by norm_num [loss]
