/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RiskAverseBrierReport
import Mathlib.Tactic

open MathlibExt.GameTheory.RiskAverseBrierReport

example : disutility (1 / 2) 1 0 = (Real.exp 1 + 1) / 2 := by simp [disutility]; ring
