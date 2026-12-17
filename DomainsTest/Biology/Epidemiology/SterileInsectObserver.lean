/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SterileInsectObserver
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Tests of initial enclosures and the sterile error law -/

open Domains.Biology.Epidemiology.SterileInsectRelease
open Real Set

private noncomputable def model : Params where
  βE := 6
  K := 2
  νE := 2
  ν := 1 / 2
  δE := 1
  δM := 1
  δF := 1
  δs := 1
  γ := 1
  βE_pos := by norm_num
  K_pos := by norm_num
  νE_pos := by norm_num
  ν_pos := by norm_num
  ν_lt_one := by norm_num
  δE_pos := by norm_num
  δM_pos := by norm_num
  δF_pos := by norm_num
  δs_pos := by norm_num
  γ_pos := by norm_num

private lemma stationary (c t : ℝ) : HasDerivWithinAt (fun _ => c) 0 (Ici 0) t :=
  (hasDerivAt_const t c).hasDerivWithinAt

-- At zero true males and zero sterile males, the true mating fraction is 0/0.
-- The observer's fertile estimate 1/2 balances a nonzero correction at gain 1.
example (t : ℝ) (ht : 0 ≤ t) :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 := by
  have h : IsClampedSolution model 0 0 0 0 0 := by
    intro s _
    norm_num [clampedAquaticField, maleField, controlledFemaleField, sterileField]
    exact stationary 0 s
  have ho : IsObserver model 1 0 (fun _ => 0 + 0) (fun _ => 1) (fun _ => 1 / 2)
      (fun _ => 1) 0 := by
    intro s _
    norm_num [clampedAquaticField, observerMaleField, maleField, controlledFemaleField,
      matingFraction, sterileField, model, max_def]
    exact ⟨stationary 1 s, stationary (1 / 2) s, stationary 1 s, stationary 0 s⟩
  exact observer_strict_order h ho zero_le_one (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl ht

-- Without releases an initial sterile error of one decays at rate one. No strict
-- initial upper bound is needed for this coordinate.
example (t : ℝ) (ht : 0 ≤ t) : exp (-t) - 0 = exp (-model.δs * t) * (exp (-0) - 0) := by
  have h : IsClampedSolution model 0 0 0 0 (fun x => exp (-x)) := by
    intro s _
    have d := (hasDerivAt_id' s).neg.exp.hasDerivWithinAt (s := Ici 0)
    norm_num [clampedAquaticField, maleField, controlledFemaleField, sterileField, model]
    exact ⟨stationary 0 s, by simpa using d, (exp_pos _).le⟩
  have ho : IsObserver model 0 0 (fun s => 0 + exp (-s)) 0 0 0 0 := by
    intro s _
    norm_num [clampedAquaticField, observerMaleField, maleField, controlledFemaleField,
      sterileField]
    exact stationary 0 s
  exact (observer_gap_bounds h ho ht).1

-- At gain zero the feedback inequality reduces to the one using the uncorrected male field.
example {p : Params} {u E M F Ms EU MU FU MsL : ℝ → ℝ}
    (h : IsClampedSolution p u E M F Ms)
    (ho : IsObserver p 0 u (fun t => M t + Ms t) EU MU FU MsL)
    (he : E 0 < EU 0) (hm : M 0 < MU 0) (hf : F 0 < FU 0)
    (hs : MsL 0 ≤ Ms 0) (hl : 0 ≤ MsL 0) {α : ℝ}
    (hα : (offspringNumber p - 1) / p.γ < α)
    (hu : ∀ t, 0 ≤ t → α * max (maleField p (EU t) (MU t)) 0 + p.δs * α * MU t ≤ u t) :
    ConvergesExp E M F := by
  apply convergesExp_of_initial_enclosure h ho le_rfl he hm hf hs hl hα p.δs_pos
  simpa [observerMaleField] using hu
