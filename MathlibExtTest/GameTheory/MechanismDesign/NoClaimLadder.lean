/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NoClaimLadder
import Mathlib.Tactic

open MathlibExt.GameTheory.NoClaimLadder

example : Fits 1 (1 / 2) (fun _ : Unit => 1) (fun _ => 3) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) := by
  norm_num [Fits]
