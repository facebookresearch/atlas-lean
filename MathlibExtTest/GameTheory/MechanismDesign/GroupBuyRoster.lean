/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GroupBuyRoster
import Mathlib.Tactic

open MathlibExt.GameTheory.GroupBuyRoster

example : Viable 2 (fun _ => 1) (fun _ : Fin 3 => 1) {0, 1} := Or.inr ⟨by decide, by simp⟩
