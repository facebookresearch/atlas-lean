/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RetainedOutputFinance
import Mathlib.Tactic

open MathlibExt.GameTheory.RetainedOutputFinance

example : payoff 3 1 2 1=3 / 2 := by norm_num [payoff]
