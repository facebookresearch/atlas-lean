/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.JointEquilibriumRepair
import Mathlib.Tactic

open MathlibExt.GameTheory.JointEquilibriumRepair

-- Each step increases by one, but a two-step path rules out radius one half.
example : ¬ ∃ v, Repair (fun i j : Fin 3 => i.val + 1=j.val) (fun i => (i.val : ℝ)) v (1 / 2) := by
  rintro ⟨v, h, edge⟩; have e := (edge 1 2 (by decide)).trans (edge 0 1 (by decide))
  have a := (abs_le.mp (h 0)).2; have b := (abs_le.mp (h 2)).1; norm_num at a b; linarith
