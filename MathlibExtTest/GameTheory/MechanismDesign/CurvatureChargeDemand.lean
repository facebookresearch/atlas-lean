/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CurvatureChargeDemand
import Mathlib.Tactic

open MathlibExt.GameTheory.CurvatureChargeDemand

example : utility (fun j => (j : ℝ)) 2 (-1) 3=6 := by norm_num [utility]
