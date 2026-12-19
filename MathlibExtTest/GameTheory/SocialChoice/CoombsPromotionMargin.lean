/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CoombsPromotionMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.CoombsPromotionMargin

example : (tallies 1 2).2.1 1=6 ∧ (tallies 1 2).2.2 2 0=7 := by decide
