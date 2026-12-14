/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ExclusiveReferralMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.ExclusiveReferralMargin

example : profit 0 (3 / 4) (fun p => (3 / 2 - p) / p) 1=5 / 4 := by norm_num [profit]
