/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.CoupleBlockingLottery
import Mathlib.Tactic

open MathlibExt.GameTheory.CoupleBlockingLottery

example : blocks 0 0=true ∧ blocks 1 1=true ∧ blocks 2 2=true := by decide
