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

-- A within-mode change of top phase leaves the gating state alone. A change of mode
-- restarts it even when the destination has a different number of gating states.
private def phases : Bool → ℕ := fun i => if i then 1 else 2
private def gates : Bool → ℕ := fun i => if i then 2 else 1

private def phaseRates : Matrix (Σ i, Fin (phases i)) (Σ i, Fin (phases i)) ℚ :=
  fun x y => if x = y then -2 else 1

private def reset : (i : Bool) → Fin (gates i) → ℚ
  | false, _ => 1
  | true, l => if l = 0 then 1/3 else 2/3

example : generator phaseRates (fun _ => 0) reset ⟨false, 0, 0⟩ ⟨false, 1, 0⟩ = 1 := by
  norm_num [generator, withinMode, Matrix.one_apply, Matrix.submatrix, phaseRates, phases, gates,
    Matrix.kronecker_apply]

example : blockProduct (m := phases) (fun _ => (1/3 : ℚ)) reset ⟨true, 0, 1⟩ = 2/9 := by
  norm_num [blockProduct, reset]
