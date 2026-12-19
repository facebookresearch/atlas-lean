/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.BlockSpliceWelfare
import Mathlib.Tactic

open MathlibExt.GameTheory.BlockSpliceWelfare

example : splice (fun i : Bool => i) id (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) {true} true = true := by simp [splice]
