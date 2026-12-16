/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.FamilyMembershipRelief
import Mathlib.Tactic

open MathlibExt.GameTheory.FamilyMembershipRelief

example : own (fun _ : Unit => 1) (fun _ => 2) 12 (1 / 2) (1 / 4) = 7 / 4 := by norm_num [own]
