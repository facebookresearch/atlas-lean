/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ForecastPrizeGap
import Mathlib.Tactic

open MathlibExt.GameTheory.ForecastPrizeGap

example : net 1 0 1=0 ∧ net 1 1 1= -(1 / 2) := by norm_num [net]
