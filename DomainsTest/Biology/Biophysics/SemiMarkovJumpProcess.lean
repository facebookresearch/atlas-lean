/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SemiMarkovJumpProcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Regression tests for finite-state semi-Markov jump processes

A period-two alternating chain with uniform waiting times on $(0,1]$ tests the model without
assuming aperiodicity. The reversal tests keep the initial and terminal boundary states distinct
as indices, so the shift is visible even on a two-state space.
-/

open Domains.Biology.Biophysics Domains.Biology.Biophysics.SemiMarkovJumpProcess
open Matrix MeasureTheory Set
open scoped NNReal

noncomputable section

namespace DomainsTest.Biology.Biophysics.SemiMarkovJumpProcess

private def unitDensity (t : Ioi (0 : ℝ)) : ℝ≥0 :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => 1) t.val

private lemma unitDensity_real (t : Ioi (0 : ℝ)) : (unitDensity t : ℝ) =
    (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t.val := by
  classical
  simp only [unitDensity, indicator_apply]
  split_ifs <;> simp

private lemma indicator_integrable {f : ℝ → ℝ}
    (h : IntegrableOn f (Ioc (0 : ℝ) 1)) :
    Integrable ((Ioc (0 : ℝ) 1).indicator f ∘ Subtype.val) waitingTimeMeasure := by
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact h

private lemma unitDensity_integral :
    ∫ t, (unitDensity t : ℝ) ∂waitingTimeMeasure = 1 := by
  simp_rw [unitDensity_real]
  rw [waitingTimeMeasure, integral_subtype_comap measurableSet_Ioi,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  simp [Measure.real, Real.volume_Ioc]

private lemma unitDensity_integrable :
    Integrable (fun t => (unitDensity t : ℝ)) waitingTimeMeasure := by
  simp_rw [unitDensity_real]
  exact indicator_integrable (integrableOn_const (by simp [Real.volume_Ioc]))

private lemma unitDensity_moment :
    Integrable (fun t : Ioi (0 : ℝ) => (t : ℝ) * (unitDensity t : ℝ)) waitingTimeMeasure ∧
      (∫ t : Ioi (0 : ℝ), (t : ℝ) * (unitDensity t : ℝ) ∂waitingTimeMeasure) = 1 / 2 := by
  classical
  have heq (t : Ioi (0 : ℝ)) : (t : ℝ) * (unitDensity t : ℝ) =
      (Ioc (0 : ℝ) 1).indicator id t.val := by
    simp only [unitDensity_real, indicator_apply]
    split_ifs <;> simp
  simp_rw [heq]
  constructor
  · exact indicator_integrable ((continuous_id.intervalIntegrable 0 1).1)
  · rw [waitingTimeMeasure, integral_subtype_comap measurableSet_Ioi,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le zero_le_one]
    norm_num [id]

private def alternatingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun b a => if b = a then 0 else 1

private lemma alternatingMatrix_sq : alternatingMatrix ^ 2 = 1 := by
  ext b a
  fin_cases b <;> fin_cases a <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, alternatingMatrix, Matrix.one_apply]

private def alternating : SemiMarkovJumpProcess (Fin 2) where
  card_ge_two := by decide
  density b a t := if b = a then 0 else unitDensity t
  measurable_density b a := by
    by_cases h : b = a
    · simp [h, measurable_const]
    · simp only [h, ite_false, unitDensity]
      exact (measurable_const.indicator measurableSet_Ioc).comp measurable_subtype_coe
  density_self := by simp
  integrable_density b a := by
    by_cases h : b = a
    · simp [h]
    · simpa [h] using unitDensity_integrable
  sum_integral_density a := by
    fin_cases a <;> norm_num [Fin.sum_univ_two, unitDensity_integral]
  finite_pos_mean a := by
    have hpos := unitDensity_moment.2.symm ▸ (by norm_num : (0 : ℝ) < 1 / 2)
    fin_cases a <;> simpa [Fin.sum_univ_two] using And.intro unitDensity_moment.1 hpos
  irreducible := by
    have h : (Matrix.of fun b a : Fin 2 => ∫ t,
        ((if b = a then 0 else unitDensity t : ℝ≥0) : ℝ) ∂waitingTimeMeasure) =
        alternatingMatrix := by
      ext b a
      by_cases h : b = a <;> simp [alternatingMatrix, h, unitDensity_integral]
    rw [h]
    have hnonneg (b a : Fin 2) : 0 ≤ alternatingMatrix b a := by
      by_cases hba : b = a <;> simp [alternatingMatrix, hba]
    apply (isIrreducible_iff_exists_pow_pos hnonneg).mpr
    intro b a
    by_cases h : b = a
    · exact ⟨2, by decide, by simp [alternatingMatrix_sq, h]⟩
    · exact ⟨1, by decide, by simp [alternatingMatrix, h]⟩

private def evenReversal : alternating.TimeReversal where
  reverse := id
  involutive := fun _ => rfl
  support b a := by
    by_cases h : b = a
    · subst b
      rfl
    · have h' : a ≠ b := Ne.symm h
      simp [jumpMatrix, alternating, h, h', unitDensity_integral]

example : 0 < alternating.jumpMatrix 1 0 := by
  change 0 < ∫ t, (unitDensity t : ℝ) ∂waitingTimeMeasure
  simp [unitDensity_integral]

example : alternating.meanResidenceTime 0 = 1 / 2 := by
  simpa [meanResidenceTime, residenceDensity, alternating, Fin.sum_univ_two] using
    unitDensity_moment.2

example (x : Fin 4 → Fin 2) (t : Fin 2 → Ioi (0 : ℝ)) :
    evenReversal.reversedDensity x t =
      alternating.density (x 0) (x 1) (t 0) * alternating.density (x 1) (x 2) (t 1) := by
  rw [TimeReversal.reversedDensity, Fin.prod_univ_two]
  rfl

example (x : Fin 4 → Fin 2) :
    evenReversal.reversedStates x 0 = x 2 ∧ evenReversal.reversedStates x 2 = x 0 :=
  ⟨rfl, rfl⟩

end DomainsTest.Biology.Biophysics.SemiMarkovJumpProcess
