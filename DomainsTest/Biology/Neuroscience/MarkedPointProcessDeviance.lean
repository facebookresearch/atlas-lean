/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.MarkedPointProcessDeviance
import Mathlib.Data.Fin.VecNotation

/-! # Checks on a silent bin, a two-neuron pattern, and a nested fit -/

open MarkedSpiking Finset

-- Three nonempty two-neuron patterns and silence have equal masses at zero logit.
example (o : Option (Fin 3)) : binMass (fun _ => 0) o = 1 / 4 := by
  have hz : (fun a : Option (Fin 3) => a.elim (0 : ℝ) (fun _ => 0)) = 0 := by
    funext a; cases a <;> rfl
  simp [binMass, Real.softmax, hz]
  <;> norm_num

-- The independent co-spike odds against silence are (1/4)/(3/4) times (1/2)/(1/2).
example : independentMass ![(1 / 4 : ℝ), 1 / 2] univ /
    independentMass ![(1 / 4 : ℝ), 1 / 2] ∅ = 1 / 3 := by
  norm_num [independentMass, Fin.prod_univ_succ]

-- With three neurons there are three pairwise intercept constraints, even with two lags.
example : (restrictedBaselines 3 (Fin 2) 2).card = 3 := by
  rw [card_restrictedBaselines]
  decide

-- A single spike in one of two equiprobable outcomes contributes -log 2; the finite initial
-- window has weight 1-β, not one.
example : adaptiveLogLikelihood (M := Unit) (H := Fin 0) (k := 1) (W := 1)
    ⟨1 / 2, by constructor <;> norm_num⟩ (fun _ _ => some ()) (fun _ _ _ => 0) (fun _ => 0) =
      -(Real.log 2) / 2 := by
  simp [adaptiveLogLikelihood, log_windowLikelihood, markLogit, Fin.sum_univ_succ]
  <;> ring

-- Fixing a nonzero coefficient leaves the other parameter free.
example (u : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} → ℝ) :
    restrictedFit {0} (fun _ => 3) u 0 = 3 ∧
      restrictedFit {0} (fun _ => 3) u 1 = u ⟨1, by decide⟩ := by
  simp [restrictedFit]
