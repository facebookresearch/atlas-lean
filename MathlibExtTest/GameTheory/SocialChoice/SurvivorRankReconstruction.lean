/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.SurvivorRankReconstruction
import Mathlib.Tactic

open MathlibExt.GameTheory.SurvivorRankReconstruction

example : sweep (fun _ : Unit => ({true, false} : Finset Bool)) 1=2 := by decide
