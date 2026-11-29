/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TumorPhenotypeSelection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! Regression tests for the tumour model's threshold maps, trait integrals and mixed boundary. -/

open Domains.Biology.CancerGenomics.TumorPhenotypeSelection
open MeasureTheory Set

namespace DomainsTest.Biology.CancerGenomics.TumorPhenotypeSelection

private noncomputable def p : Parameters where
  βn := 1
  θ := 1
  βo := 1
  βg := 1
  βl := 1
  αo := 2
  αg := 4
  γo := 4
  γg := 6
  ηo := 2
  ηl := 3
  κ := 5
  decayOxygen := 1
  decayGlucose := 1
  decayLactate := 1
  ζo := 1
  ζg := 1
  ζl := 1
  oxygenLow := 1
  oxygenHigh := 3
  lactateLow := 2
  lactateHigh := 6

-- Check both threshold endpoints and the interpolated branch, including the complement for oxygen.
example : p.oxygenWeight 1 = 0 ∧ p.oxygenWeight 3 = 1 ∧ p.oxygenWeight 2 = 1 / 2 ∧
    p.optimalHypoxiaResistance 1 = 1 ∧ p.optimalHypoxiaResistance 3 = 0 ∧
    p.optimalAcidityResistance 2 = 0 ∧ p.optimalAcidityResistance 6 = 1 ∧
    p.optimalAcidityResistance 5 = 3 / 4 := by
  norm_num [p, Parameters.oxygenWeight, Parameters.optimalHypoxiaResistance,
    Parameters.optimalAcidityResistance, thresholdRamp]

-- The optima and penalties differ, so swapping the two trait coordinates changes the result.
example : p.fitness 2 4 5 1 (0, 1) = -75 / 16 := by
  norm_num [p, Parameters.fitness, Parameters.oxidativeProliferation,
    Parameters.glycolyticProliferation, Parameters.oxygenWeight,
    Parameters.optimalHypoxiaResistance, Parameters.optimalAcidityResistance, thresholdRamp]

example (t x : ℝ) (u : Fields) (h : ∀ y, u.n t x y = 0) : u.meanTraits t x = none := by
  simp [Fields.meanTraits, Fields.totalDensity, h]

private theorem unitIntervalVolume : (volume : Measure ℝ).real traitInterval = 1 := by
  norm_num [traitInterval, measureReal_def, Real.volume_Icc]

private theorem totalDensity_const (t x : ℝ) (u : Fields) (c : ℝ)
    (h : ∀ y, u.n t x y = c) : u.totalDensity t x = c := by
  rw [Fields.totalDensity]
  simp_rw [h]
  rw [setIntegral_const, traitSquare, Measure.volume_eq_prod, measureReal_prod_prod,
    unitIntervalVolume, mul_one, one_smul]

-- Each normalized first moment of the uniform positive distribution is 1/2.
example (t x : ℝ) (u : Fields) (h : ∀ y, u.n t x y = 1) :
    u.meanTraits t x = some (1 / 2, 1 / 2) := by
  have h₀ : (∫ _ : ℝ in traitInterval, (1 : ℝ)) = 1 := by
    rw [setIntegral_const, unitIntervalVolume, one_smul]
  have h₁ : (∫ z : ℝ in traitInterval, z) = 1 / 2 := by
    rw [traitInterval, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
    norm_num
  have hρ : u.totalDensity t x = 1 := totalDensity_const t x u 1 h
  have hy₁ : (∫ y in traitSquare, y.1 * (1 : ℝ)) = 1 / 2 := by
    rw [traitSquare, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun z : ℝ ↦ z) (fun _ : ℝ ↦ (1 : ℝ)), h₁, h₀, mul_one]
  have hy₂ : (∫ y in traitSquare, y.2 * (1 : ℝ)) = 1 / 2 := by
    have hp : (∫ y in traitSquare, (1 : ℝ) * y.2) = 1 / 2 := by
      rw [traitSquare, Measure.volume_eq_prod,
        setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun z : ℝ ↦ z), h₀, h₁, one_mul]
    simpa only [one_mul, mul_one] using hp
  simp only [Fields.meanTraits, hρ, zero_lt_one, ↓reduceIte, h, hy₁, hy₂, div_one]

private noncomputable def boundaryValues : BoundaryValues := ⟨4, 2, 1, 1 / 2, 1⟩

private noncomputable def boundaryFields : Fields where
  n := fun _ _ _ ↦ 0
  oxygen := fun _ x ↦ 4 - (7 / 2) * x
  glucose := fun _ x ↦ 2 - x
  lactate := fun _ x ↦ 1 + x * (2 - x)

-- The far lactate value is not fixed to the vessel value. The two other solutes have nonzero
-- spatial slopes, but satisfy Dirichlet conditions at both ends.
example : BoundaryConditions 1 1 boundaryValues boundaryFields ∧
    boundaryFields.lactate 1 1 ≠ boundaryValues.lactateVessel := by
  constructor
  · constructor
    · intro t _ y _ x _
      exact (hasDerivAt_const x 0).hasDerivWithinAt
    · intro t _ x _ y₁ _ y₂ _
      exact (hasDerivAt_const y₁ 0).hasDerivWithinAt
    · intro t _ x _ y₁ _ y₂ _
      exact (hasDerivAt_const y₂ 0).hasDerivWithinAt
    · intro t _
      norm_num [boundaryFields, boundaryValues]
    · intro t _
      norm_num [boundaryFields, boundaryValues]
    · intro t _
      norm_num [boundaryFields, boundaryValues]
    · intro t _
      norm_num [boundaryFields, boundaryValues]
    · intro t _
      norm_num [boundaryFields, boundaryValues]
    · intro t _
      have h := (hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_id (1 : ℝ)).const_sub 2)
      have h' := h.const_add 1
      norm_num [boundaryFields, id] at h' ⊢
      exact h'.hasDerivWithinAt
  · norm_num [boundaryFields, boundaryValues]

end DomainsTest.Biology.CancerGenomics.TumorPhenotypeSelection
