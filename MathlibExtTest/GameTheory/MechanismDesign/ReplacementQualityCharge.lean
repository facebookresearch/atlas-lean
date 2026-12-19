/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ReplacementQualityCharge
import Mathlib.Tactic

open MathlibExt.GameTheory.ReplacementQualityCharge

example : cost 4 1 0 (1 / 2) = 4 := by norm_num [cost]
