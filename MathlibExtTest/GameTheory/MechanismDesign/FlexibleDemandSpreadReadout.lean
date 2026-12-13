/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FlexibleDemandSpreadReadout
import Mathlib.Tactic

open MathlibExt.GameTheory.FlexibleDemandSpreadReadout

example : charge 3 4 0 + charge 3 4 12=8 := by norm_num [charge]
