/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PartnershipExitFees
import Mathlib.Tactic

open MathlibExt.GameTheory.PartnershipExitFees

example : gain (2 / 3) (2 / 3)=4 / 27 := by
  have h := (optimalFees (1 / 2) (by norm_num) (by norm_num)).2.2.2.1 (by norm_num)
  norm_num at h ⊢; exact h
