/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MatchingOptionBreakFee
import Mathlib.Tactic

open MathlibExt.GameTheory.MatchingOptionBreakFee

example : gain 1 0 (1 / 4)=1 / 8 := by norm_num [gain]
