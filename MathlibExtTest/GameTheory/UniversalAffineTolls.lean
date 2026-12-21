/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UniversalAffineTolls
import Mathlib.Tactic

open MathlibExt.GameTheory.UniversalAffineTolls

example : Wardrop (fun _ : Bool => 1) (fun i => if i then 2 else 0)
    (fun i => if i then 0 else 1) (fun i => if i then 1 else 2) := by
  intro i j _; cases i <;> cases j <;> norm_num
