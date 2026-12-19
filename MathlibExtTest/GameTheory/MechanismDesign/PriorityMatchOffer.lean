/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PriorityMatchOffer
import Mathlib.Tactic

open MathlibExt.GameTheory.PriorityMatchOffer

example : payoff 4 8 (1 / 2) 1 0 (some 5) = 3 := by norm_num [payoff]
