/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RunoffPromotionBudget
import Mathlib.Tactic

open MathlibExt.GameTheory.RunoffPromotionBudget

example : Loses 11 7 3 0 8 2 1 0 0 → False := by norm_num [Loses]
