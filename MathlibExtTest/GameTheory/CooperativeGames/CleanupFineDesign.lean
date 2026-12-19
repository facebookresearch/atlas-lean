/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CleanupFineDesign
import Mathlib.Tactic

open MathlibExt.GameTheory.CleanupFineDesign

example : bill (fun _ : Fin 1 => 2) (fun _ => 3) 1 Finset.univ (fun _ => 0)=3 := by
  norm_num [bill]
