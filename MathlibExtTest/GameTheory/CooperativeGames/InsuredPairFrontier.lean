/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.InsuredPairFrontier
import Mathlib.Tactic

open MathlibExt.GameTheory.InsuredPairFrontier

example : ce (fun _ : Unit => 1) (fun _ => 0)=0 := by simp [ce]
