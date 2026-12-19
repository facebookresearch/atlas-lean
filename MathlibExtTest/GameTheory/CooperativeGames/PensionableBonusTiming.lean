/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PensionableBonusTiming
import Mathlib.Tactic

open MathlibExt.GameTheory.PensionableBonusTiming

example : credit 10 2 30 0=30 ∧ credit 10 2 30 10=50 := by norm_num [credit]
