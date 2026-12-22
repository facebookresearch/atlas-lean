/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.UndividedClaimDollarBands
import Mathlib.Tactic

open MathlibExt.GameTheory.UndividedClaimDollarBands

example : dollarRow 2 1 0=3 ∧ dollarRow 2 1 1=2 := by decide
