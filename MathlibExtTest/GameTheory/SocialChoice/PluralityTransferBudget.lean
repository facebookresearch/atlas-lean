/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PluralityTransferBudget
import Mathlib.Tactic

open MathlibExt.GameTheory.PluralityTransferBudget

example : CanWin 2 (fun i : Bool => if i then 5 else 4) 2 ∧
    ¬CanWin 2 (fun i : Bool => if i then 5 else 4) 1 := by simp [budget]
