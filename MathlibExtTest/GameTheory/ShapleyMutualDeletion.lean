/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyMutualDeletion
import Mathlib.Tactic

open MathlibExt.GameTheory.ShapleyMutualDeletion MathlibExt.GameTheory.ShapleyValue

example : shapleyFormula (retained (fun _ : Unit => (Finset.univ : Finset Bool))
    (fun _ => 8) {false}) true = 0 := by simp [retained]
