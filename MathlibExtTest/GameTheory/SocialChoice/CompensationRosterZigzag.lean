/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CompensationRosterZigzag
import Mathlib.Tactic

open MathlibExt.GameTheory.CompensationRosterZigzag

example : bill (fun _ : Fin 1 => 2) (fun _ => 1) 3 (-5) 0=36 := by norm_num [bill]
