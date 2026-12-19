/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SquarePotentialError
import Mathlib.Tactic

open MathlibExt.GameTheory.SquarePotentialError

example : Fits (fun _ => 2) (fun _ => 1) (fun _ => 0) 2 := by intro i; norm_num
example : ¬ ∃ φ, Fits (fun _ => 2) (fun _ => 1) φ 1 := by
  rintro ⟨φ, h⟩
  have b := (minimax_error (fun _ => 2) (fun _ => 1) (by intro i; norm_num)).1.2 ⟨φ, h⟩
  norm_num at b
