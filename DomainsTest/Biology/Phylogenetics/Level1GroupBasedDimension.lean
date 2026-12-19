/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.Level1GroupBasedDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Checks of the two displayed-tree terms of the CFN triangle -/

@[expose] public section

open Phylogenetics

private noncomputable def weights : Fin 6 → Bool → ℂ :=
  ![fun _ => 1, fun _ => 1, fun _ => 1, fun b => if b then 11 else 7,
    fun b => if b then 5 else 3, fun b => if b then 17 else 13]

example : cfnTriangleFourier weights (false, false) = 60 ∧
    cfnTriangleFourier weights (false, true) = 100 ∧
    cfnTriangleFourier weights (true, false) = 106 ∧
    cfnTriangleFourier weights (true, true) = 118 := by
  norm_num [cfnTriangleFourier, weights]

example : cfnTriangleFourier (fun _ _ => 0) = 0 := by
  funext i
  simp [cfnTriangleFourier]
