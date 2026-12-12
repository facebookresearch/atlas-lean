/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.KStepEvolutionaryRescue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Tests for the k-step rescue decomposition -/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped NNReal ENNReal unitInterval
open Domains.Biology.PopulationGenetics.KStepEvolutionaryRescue

-- The continuous extension at zero growth differs from totalized division in the printed form.
example : lineageRescue 0 (1 / 2) = 1 - exp (-1) := by norm_num [lineageRescue]

example (m : ℝ) : lineageRescue m 0 = 0 := by simp [lineageRescue, Real.sqrt_sq_eq_abs]

-- A normalized test density uniform on the unit interval ending at b.
private noncomputable def uniformMutants (b : ℝ) : MutationModel where
  U := 1
  maximum := b
  density := fun _ => (Ioc (b - 1) b).indicator (fun _ => (1 : ℝ≥0))
  measurable_density := by
    have hf : Measurable ((Ioc (b - 1) b).indicator (fun _ : ℝ => (1 : ℝ≥0))) :=
      measurable_const.indicator measurableSet_Ioc
    exact hf.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  normalized := by
    intro m
    have hh : (fun y => (↑((Ioc (b - 1) b).indicator (fun _ => (1 : ℝ≥0)) y) : ℝ≥0∞)) =
        (Ioc (b - 1) b).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ Ioc (b - 1) b <;> simp [hy]
    rw [hh, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Iic_self]
    simp

-- Nonpositive growth gives zero rescue rate at every path length.
example (k : ℕ) (m : ℝ) : (uniformMutants 0).stepRate k m = 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [MutationModel.stepRate_one, uniformMutants]
    | succ j => simp [MutationModel.stepRate_add_two, ih, lineageRescue, Real.sqrt_sq_eq_abs]

-- Moving the same normalized density onto (0,1] makes the one-step rate strictly positive.
example (m : ℝ) : 0 < (uniformMutants 1).stepRate 1 m := by
  rw [MutationModel.stepRate_one]
  simp only [uniformMutants, sub_self, Set.Icc.coe_one, one_mul]
  have heq := setIntegral_congr_fun (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
    (f := fun y => (↑((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0)) y) : ℝ) * establishment y)
    (g := establishment) (fun y hy => by simp [hy])
  rw [heq, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : Continuous establishment := by unfold establishment; fun_prop
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable ..) _ zero_lt_one
  intro y hy
  apply sub_pos.mpr (exp_lt_one_iff.mpr ?_)
  rw [max_eq_left hy.1.le]
  linarith [hy.1]

-- Two mutations: failure to establish applies to the first mutant; one further step remains.
example (D : MutationModel) (m : ℝ) : D.stepRate 2 m = D.U * ∫ y in Iic D.maximum,
    (D.density m y : ℝ) * (1 - establishment y) * lineageRescue y (D.stepRate 1 y) :=
  D.stepRate_add_two 0 m
