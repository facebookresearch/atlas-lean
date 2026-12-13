/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.LotteryPromotionLoss
import Mathlib.Tactic

open MathlibExt.GameTheory.LotteryPromotionLoss

example : margin 4 10 7 0 1=16 ∧ margin 4 10 7 1 2=8 := by norm_num [margin]
