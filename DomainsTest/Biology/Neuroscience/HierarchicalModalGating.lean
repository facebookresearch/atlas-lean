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
  norm_num [generator, withinMode, Matrix.one_apply, Matrix.kroneckerMap,
    Matrix.submatrix, phaseRates, kinetics, phases, gates]
example : generator phaseRates kinetics reset ⟨true, 0, 1⟩ ⟨true, 0, 0⟩ = 3 := by
  norm_num [generator, withinMode, Matrix.one_apply, Matrix.kroneckerMap,
    Matrix.submatrix, phaseRates, kinetics, phases, gates]
example : generator phaseRates kinetics reset ⟨true, 0, 0⟩ ⟨true, 0, 0⟩ = -5 := by
  norm_num [generator, withinMode, Matrix.one_apply, Matrix.kroneckerMap,
    Matrix.submatrix, phaseRates, kinetics, phases, gates]

example : blockProduct (m := phases) (fun _ => (1/3 : ℚ)) reset ⟨true, 0, 1⟩ = 2/9 := by
  norm_num [blockProduct, reset, gates]

private def twoRates : Matrix (Σ _ : Bool, Fin 1) (Σ _ : Bool, Fin 1) ℝ :=
  fun x y => if x.1 then (if y.1 then -3 else 3) else (if y.1 then 2 else -2)

-- At time zero the flux through the target is 2 × 3, not the conditional exit rate 3.
-- This remains true for arbitrary finite gating chains and normalized restart rows.
open Matrix in
example {n : Bool → ℕ} (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (p : ∀ i, Fin (n i) → ℝ) (hq : ∀ i, Q i *ᵥ 1 = 0) (hp : ∀ i, ∑ k, p i k = 1)
    (w : Fin (n false) → ℝ) (hw : ∑ k, w k = 1) :
    let G (i j : Bool) := (generator twoRates Q p).submatrix
      (fun x : Fin 1 × Fin (n i) => ⟨i, x⟩) (fun y : Fin 1 × Fin (n j) => ⟨j, y⟩)
    ((fun x => w x.2) ᵥ* G false true) ⬝ᵥ (G true false *ᵥ 1) = 6 := by
  intro G
  have hm : twoRates *ᵥ 1 = 0 := by
    funext ⟨i, a⟩
    cases i <;> norm_num [twoRates, mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_bool]
  have h := (modal_sojourn_from_outside twoRates Q p false true (by decide) hm hq hp
    (fun _ => 1) w hw 0).2.2
  have hs : Finset.univ.erase true = {false} := by decide
  simp only [zero_smul, NormedSpace.exp_zero, one_mulVec] at h
  simpa [G, hs, mulVec, vecMul, dotProduct, twoRates, submatrix,
    show (2 : ℝ) * 3 = 6 by norm_num] using h
