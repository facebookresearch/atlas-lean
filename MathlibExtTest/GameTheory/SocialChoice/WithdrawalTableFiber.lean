/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.WithdrawalTableFiber
import Mathlib.Tactic

open MathlibExt.GameTheory.WithdrawalTableFiber

example : Explains 0 (fun _ _ : Bool => 0) (fun _ => 0) (fun _ _ => 0) := by simp [Explains]
