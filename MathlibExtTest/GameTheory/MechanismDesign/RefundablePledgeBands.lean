/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RefundablePledgeBands
import Mathlib.Tactic

open MathlibExt.GameTheory.RefundablePledgeBands

example : payoff 5 2 2 10 (1 / 2) = 1 ∧ payoff 5 2 3 10 (1 / 2) = 7 := by norm_num [payoff]
