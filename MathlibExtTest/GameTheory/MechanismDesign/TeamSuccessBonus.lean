/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TeamSuccessBonus
import Mathlib.Tactic

open MathlibExt.GameTheory.TeamSuccessBonus

example (p : ℝ) (r b : Empty → ℝ) : Stable p r (fun _ => 0) b := by
  intro S D _; simp [Subsingleton.elim D ∅, Subsingleton.elim S ∅]
