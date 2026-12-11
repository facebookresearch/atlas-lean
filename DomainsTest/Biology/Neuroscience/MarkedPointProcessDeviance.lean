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
  cases o <;> norm_num [binMass, Real.softmax, Fintype.sum_option]

-- The independent co-spike odds against silence are (1/4)/(3/4) times (1/2)/(1/2).
example : independentMass ![(1 / 4 : ℝ), 1 / 2] univ /
    independentMass ![(1 / 4 : ℝ), 1 / 2] ∅ = 1 / 3 := by
  norm_num [independentMass, Fin.prod_univ_succ]

-- The table (2/5,1/10,1/10,2/5) has both marginals 1/2. Its observed pair mass is not
-- the independent mass 1/4, but the two pair-versus-silence odds are exactly equal.
example : let p := ![(1 / 2 : ℝ), 1 / 2]
    (2 / 5 : ℝ) ≠ independentMass p univ ∧
      (2 / 5 : ℝ) / (2 / 5) = independentMass p univ / independentMass p ∅ := by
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
  norm_num [adaptiveLogLikelihood, log_windowLikelihood, markLogit, div_eq_mul_inv, mul_comm]

-- Equal-length shifts give the same law, not merely the same expected squared norm.
example : contrastLaw ![(3 : ℝ), 4] = contrastLaw ![(5 : ℝ), 0] := by
  apply contrastLaw_eq_of_sum_sq_eq _ _ rfl
  norm_num [Fin.sum_univ_succ]

-- The scalar plug-in version returns zero for a central law, at a nontrivial level.
example : plugInYouden 2 0 ⟨1 / 20, by constructor <;> norm_num⟩ = 0 := by
  have hα : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  simpa [plugInYouden] using youden_zero (Fin 3) hα

-- Fixing a nonzero coefficient leaves the other parameter free.
example (u : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} → ℝ) :
    restrictedFit {0} (fun _ => 3) u 0 = 3 ∧
      restrictedFit {0} (fun _ => 3) u 1 = u ⟨1, by decide⟩ := by
  simp [restrictedFit]
