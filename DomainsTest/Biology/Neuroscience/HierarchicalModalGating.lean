/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.HierarchicalModalGating
import Mathlib.Tactic.NormNum

/-! # Checks for a modal switch and for a within-mode transition -/

open Domains.Biology.Neuroscience.HierarchicalModalGating

private def top : Matrix (Σ _ : Bool, Fin 1) (Σ _ : Bool, Fin 1) ℚ :=
  fun x y => if x.1 = y.1 then -3 else 3

private def kinetics : Matrix (Fin 2) (Fin 2) ℚ := fun k l => if k = l then -2 else 2

private def entry (i : Bool) (l : Fin 2) : ℚ := if i then (if l = 0 then 1/3 else 2/3)
  else (if l = 0 then 1 else 0)

example : generator top (fun _ => kinetics) entry ⟨false, 0, 0⟩ ⟨true, 0, 1⟩ = 2 := by
  norm_num [generator, top, entry]

example : generator top (fun _ => kinetics) entry ⟨false, 0, 1⟩ ⟨false, 0, 0⟩ = 2 := by
  norm_num [generator, withinMode, top, kinetics, Matrix.one_apply, Matrix.kronecker_apply]

example : generator top (fun _ => kinetics) entry ⟨false, 0, 0⟩ ⟨false, 0, 0⟩ = -5 := by
  norm_num [generator, withinMode, top, kinetics, Matrix.one_apply, Matrix.kronecker_apply,
    Matrix.submatrix]
