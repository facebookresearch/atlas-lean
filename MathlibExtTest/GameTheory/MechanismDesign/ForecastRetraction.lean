/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ForecastRetraction
import Mathlib.Tactic

open MathlibExt.GameTheory.ForecastRetraction

example : charge (1 / 2) (1 / 2) (1 / 2) 0=
    charge (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by norm_num [charge]
