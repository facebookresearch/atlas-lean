/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.VetoMiddleSlate
import Mathlib.Tactic

open MathlibExt.GameTheory.VetoMiddleSlate

example : Forces true 1 2 [false, true] (fun n => n + 1) := by
  apply (security _ _ (fun _ _ h => by exact_mod_cast Nat.add_le_add_right h 1) _ _).1.mpr
  norm_num
