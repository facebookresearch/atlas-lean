/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.ForcedPartnerCycleLoss
import Mathlib.Tactic

open MathlibExt.GameTheory.ForcedPartnerCycleLoss

example : quote ![1, 1, 1] ![1, 0, 0] 0 true=2 := by norm_num [quote, Fin.sum_univ_three]
