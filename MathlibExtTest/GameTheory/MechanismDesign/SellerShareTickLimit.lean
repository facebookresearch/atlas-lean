/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SellerShareTickLimit
import Mathlib.Tactic

open MathlibExt.GameTheory.SellerShareTickLimit

example : payoff 1 3 2 2=(0, 1) ∧ payoff 1 3 2 (21 / 10)=(1, 2) := by norm_num [payoff]
