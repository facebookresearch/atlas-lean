/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ContestRebateRoster
import Mathlib.Tactic

open MathlibExt.GameTheory.ContestRebateRoster

example : utility 2 (1 / 2) 1 1=1 := by norm_num [utility]
