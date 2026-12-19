/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DebtVoteLiquidation
import Mathlib.Tactic

open MathlibExt.GameTheory.DebtVoteLiquidation

example : receipt 1 1 (3 / 10) 1=1 ∧ receipt 1 1 (3 / 10) 4=19 / 10 := by norm_num [receipt]
