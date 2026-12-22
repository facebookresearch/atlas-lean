/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ReportPricedPosition
import Mathlib.Tactic

open MathlibExt.GameTheory.ReportPricedPosition

example : net (1 / 2) (1 / 4) 0 (1 / 2) 0= -1 / 4 := by norm_num [net]
