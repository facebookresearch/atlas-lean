/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.FellerPoissonMark

/-! # Boundary cases for marked branching diffusions -/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped NNReal
open MathlibExt.Probability.FellerBranchingDiffusion

-- Zero initial mass realizes the full forward model at every decline and mark rate.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (a L : ℝ≥0) :
    IsDoomedMarkedDiffusion P (fun _ _ => 0) (fun _ => univ) 0 a L where
  measurable_mass _ _ := measurable_const
  measurable_unmarked _ _ := MeasurableSet.univ
  unmarked_antitone := antitone_const.antitoneOn _
  unmarked_zero := rfl
  mass_zero := by simp
  extinction := by simp
  forward := by
    intro u hu t ht
    simpa using (hasDerivWithinAt_const t (Ici 0) (1 : ℝ))

-- At criticality with positive marking rate the mark probability is not zero.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ → Ω → ℝ≥0} {A : ℝ → Set Ω} (h : IsDoomedMarkedDiffusion P Z A 1 0 (1 / 2)) :
    P.real (⋂ n : ℕ, A n)ᶜ = 1 - exp (-1) := by
  simpa using h.prob_ever_marked

-- A neutral unmarked population has vanishing survival probability, not unit probability.
example : Tendsto (fun n : ℕ => 1 - (transitionKernel 1 0 n 3).real {0}) atTop (𝓝 0) := by
  simpa using tendsto_transitionKernel_survival (by norm_num : (0 : ℝ) < 1) 0 3
