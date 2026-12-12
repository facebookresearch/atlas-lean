/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BinaryMenuError
import Mathlib.Tactic

open MathlibExt.GameTheory.BinaryMenuError

private def bval : Bool → ℝ | false => 4 | true => 2
example : Compatible bval id (fun i => if i then 3 else 0) 1 := by
  intro i j; cases i <;> cases j <;> norm_num [bval]
example : ¬ ∃ p, Compatible bval id p (1 / 2) := by
  rintro ⟨p, c⟩; have x := c false true; have y := c true false
  norm_num [bval] at x y; linarith
