/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.EffectiveInfoGaussianMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open GaussianMapInformation MeasureTheory
open scoped NNReal Classical

-- A nonzero output offset with unequal deviations: constancy is needed only inside the cube.
example (L : Set.Ioi (0 : ℝ)) (c : Fin 2 → ℝ) :
    let Q := Metric.closedBall (0 : Fin 2 → ℝ) (L : ℝ)
    let f := Q.piecewise (fun _ => c) id
    effectiveInformation L f (Measurable.piecewise measurableSet_closedBall measurable_const
      measurable_id) ![1, 2] = 0 := by
  dsimp only
  apply effectiveInformation_eq_zero_of_constantOn _ _ _ _ c
  intro x hx
  exact Set.piecewise_eq_of_mem _ _ _ hx

private theorem det_plane_id : (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).det = 1 := LinearMap.det_id

attribute [local simp] det_plane_id

-- The noiseless identity channel sends uniform density to itself in dimension two.
example (L : Set.Ioi (0 : ℝ)) (x : Fin 2 → ℝ) (hx : x ∈ Metric.closedBall 0 (L : ℝ)) :
    signalDensity L id x = ((2 * (L : ℝ)) ^ 2)⁻¹ := by
  simp [signalDensity, hx, fderiv_id]

-- With the identity signal, deviations one and two contribute a single log two noise penalty.
example (L : Set.Ioi (0 : ℝ)) :
    entropyEstimate L (id : (Fin 2 → ℝ) → Fin 2 → ℝ) ![1, 2]
        (by intro i; fin_cases i <;> norm_num) =
      2 * Real.log (2 * (L : ℝ)) - (1 + Real.log (2 * Real.pi)) - Real.log 2 := by
  have hs (i : Fin 2) : (![1, 2] : Fin 2 → ℝ≥0) i ≠ 0 := by fin_cases i <;> norm_num
  rw [entropyEstimate_eq L id contDiff_id Function.injective_id.injOn (by simp [fderiv_id]) _ hs]
  norm_num [fderiv_id, Fin.sum_univ_two]
