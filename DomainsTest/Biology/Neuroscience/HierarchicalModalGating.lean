/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.HierarchicalModalGating
import Mathlib.Tactic.NormNum

/-! # A two-mode chain with unequal numbers of phases and gating states -/

@[expose] public section

open Domains.Biology.Neuroscience.HierarchicalModalGating

private abbrev phases : Bool → ℕ
  | false => 2
  | true => 1

private abbrev gates : Bool → ℕ
  | false => 1
  | true => 2

private def phaseRates : Matrix (Σ i, Fin (phases i)) (Σ i, Fin (phases i)) ℚ :=
  fun x y => if x = y then -2 else 1

private def kinetics : (i : Bool) → Matrix (Fin (gates i)) (Fin (gates i)) ℚ
  | false => 0
  | true => fun k l => if k = l then -3 else 3

private def reset : (i : Bool) → Fin (gates i) → ℚ
  | false => fun _ => 1
  | true => fun l => if l = 0 then 1/3 else 2/3

-- Switching modes samples the destination's reset law, not the source's law.
example : generator phaseRates kinetics reset ⟨false, 1, 0⟩ ⟨true, 0, 1⟩ = 2/3 := by
  norm_num [generator, phaseRates, reset, phases, gates]
example : generator phaseRates kinetics reset ⟨true, 0, 1⟩ ⟨false, 0, 0⟩ = 1 := by
  norm_num [generator, phaseRates, reset, phases, gates]

-- Within a mode, a top-phase move and a gating move use their own rates.
example : generator phaseRates kinetics reset ⟨false, 0, 0⟩ ⟨false, 1, 0⟩ = 1 := by
  norm_num [generator, withinMode, Matrix.one_apply, Matrix.kronecker_apply,
    Matrix.submatrix, phaseRates, kinetics, phases, gates]
example : generator phaseRates kinetics reset ⟨true, 0, 1⟩ ⟨true, 0, 0⟩ = 3 := by
  norm_num [generator, withinMode, Matrix.one_apply, Matrix.kronecker_apply,
    Matrix.submatrix, phaseRates, kinetics, phases, gates]
example : generator phaseRates kinetics reset ⟨true, 0, 0⟩ ⟨true, 0, 0⟩ = -5 := by
  norm_num [generator, withinMode, Matrix.one_apply, Matrix.kronecker_apply,
    Matrix.submatrix, phaseRates, kinetics, phases, gates]

example : blockProduct (m := phases) (fun _ => (1/3 : ℚ)) reset ⟨true, 0, 1⟩ = 2/9 := by
  norm_num [blockProduct, reset, gates]
