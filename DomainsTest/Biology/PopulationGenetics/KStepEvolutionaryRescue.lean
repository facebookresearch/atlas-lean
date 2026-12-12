/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.KStepEvolutionaryRescue

/-! # Tests for the k-step rescue decomposition -/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped NNReal ENNReal unitInterval
open Domains.Biology.PopulationGenetics.KStepEvolutionaryRescue

-- The continuous extension at zero growth differs from totalized division in the printed form.
example : lineageRescue 0 (1 / 2) = 1 - exp (-1) := by norm_num [lineageRescue]

example (m : ℝ) : lineageRescue m 0 = 0 := by simp [lineageRescue, Real.sqrt_sq_eq_abs]

-- A mutant cannot establish directly if its entire growth distribution is nonpositive.
private noncomputable def nonpositiveMutants : MutationModel where
  U := 1
  maximum := 0
  density := fun _ => (Ioc (-1 : ℝ) 0).indicator (fun _ => (1 : ℝ≥0))
  measurable_density := (measurable_const.indicator measurableSet_Ioc).comp measurable_snd
  normalized := by
    intro m
    have hh : (fun y => (↑((Ioc (-1 : ℝ) 0).indicator (fun _ => (1 : ℝ≥0)) y) : ℝ≥0∞)) =
        (Ioc (-1 : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ Ioc (-1 : ℝ) 0 <;> simp [hy]
    rw [hh, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Iic_self]
    simp

example (k : ℕ) (m : ℝ) : nonpositiveMutants.stepRate k m = 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [MutationModel.stepRate_one, nonpositiveMutants]
    | succ j => simp [MutationModel.stepRate_add_two, ih, lineageRescue, Real.sqrt_sq_eq_abs]

-- Two mutations: failure to establish applies to the first mutant; one further step remains.
example (D : MutationModel) (m : ℝ) : D.stepRate 2 m = D.U * ∫ y in Iic D.maximum,
    (D.density m y : ℝ) * (1 - establishment y) * lineageRescue y (D.stepRate 1 y) :=
  D.stepRate_add_two 0 m
