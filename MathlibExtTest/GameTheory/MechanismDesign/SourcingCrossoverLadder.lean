/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SourcingCrossoverLadder
import Mathlib.Tactic

open MathlibExt.GameTheory.SourcingCrossoverLadder

example : bill (fun _ => 2) (fun _ => 1) (fun _ => 3) {0}=11 := by norm_num [bill]
