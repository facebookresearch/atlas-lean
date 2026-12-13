/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.WarrantyCareShortfall
import Mathlib.Tactic

open MathlibExt.GameTheory.WarrantyCareShortfall

example : outlays (1 / 2) (1 / 2) (3 / 4) (3 / 4) 4 2 3 0 true true=(3 / 2,-1 / 2) := by
  norm_num [outlays]
