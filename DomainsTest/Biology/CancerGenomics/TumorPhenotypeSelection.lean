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
import Mathlib.Tactic.Ring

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

-- Check saturation outside the threshold interval as well as interpolation away from the midpoint.
example : p.oxygenWeight (1 / 2) = 0 ∧ p.oxygenWeight 4 = 1 ∧ p.oxygenWeight (5 / 2) = 3 / 4 ∧
    p.optimalHypoxiaResistance (1 / 2) = 1 ∧ p.optimalHypoxiaResistance 4 = 0 ∧
    p.optimalHypoxiaResistance (5 / 2) = 1 / 4 ∧
    p.optimalAcidityResistance 1 = 0 ∧ p.optimalAcidityResistance 7 = 1 := by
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

private theorem integral_one_unitInterval : (∫ _ : ℝ in traitInterval, (1 : ℝ)) = 1 := by
  rw [setIntegral_const, unitIntervalVolume, one_smul]

private theorem integral_id_unitInterval : (∫ z : ℝ in traitInterval, z) = 1 / 2 := by
  rw [traitInterval, unitInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
  norm_num

-- In this non-uniform fixture the mass is 2, and the first and second means differ.
example (t x : ℝ) (u : Fields) (h : ∀ y, u.n t x y = 1 + 2 * y.1) :
    u.totalDensity t x = 2 ∧ u.meanTraits t x = some (7 / 12, 1 / 2) := by
  have hc₀ : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hc₁ : IntervalIntegrable (fun z : ℝ ↦ z) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hc₂ : IntervalIntegrable (fun z : ℝ ↦ 2 * z) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc₃ : IntervalIntegrable (fun z : ℝ ↦ 2 * z ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hmass : (∫ z : ℝ in traitInterval, 1 + 2 * z) = 2 := by
    rw [traitInterval, unitInterval, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_add hc₀ hc₂,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hfirst : (∫ z : ℝ in traitInterval, z * (1 + 2 * z)) = 7 / 6 := by
    simp_rw [show ∀ z : ℝ, z * (1 + 2 * z) = z + 2 * z ^ 2 by intro z; ring]
    rw [traitInterval, unitInterval, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_add hc₁ hc₃,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  have hρ : u.totalDensity t x = 2 := by
    rw [Fields.totalDensity]
    simp_rw [h]
    have hp : (∫ y in traitSquare, (1 + 2 * y.1) * (1 : ℝ)) = 2 := by
      rw [traitSquare, Measure.volume_eq_prod,
        setIntegral_prod_mul (fun z : ℝ ↦ 1 + 2 * z) (fun _ : ℝ ↦ (1 : ℝ)),
        hmass, integral_one_unitInterval, mul_one]
    simpa only [mul_one] using hp
  have hy₁ : (∫ y in traitSquare, y.1 * (1 + 2 * y.1)) = 7 / 6 := by
    have hp : (∫ y in traitSquare, (y.1 * (1 + 2 * y.1)) * (1 : ℝ)) = 7 / 6 := by
      rw [traitSquare, Measure.volume_eq_prod,
        setIntegral_prod_mul (fun z : ℝ ↦ z * (1 + 2 * z)) (fun _ : ℝ ↦ (1 : ℝ)),
        hfirst, integral_one_unitInterval, mul_one]
    simpa only [mul_one] using hp
  have hy₂ : (∫ y in traitSquare, y.2 * (1 + 2 * y.1)) = 1 := by
    have hp : (∫ y in traitSquare, (1 + 2 * y.1) * y.2) = 1 := by
      rw [traitSquare, Measure.volume_eq_prod,
        setIntegral_prod_mul (fun z : ℝ ↦ 1 + 2 * z) (fun z : ℝ ↦ z),
        hmass, integral_id_unitInterval]
      norm_num
    simpa only [mul_comm] using hp
  refine ⟨hρ, ?_⟩
  simp only [Fields.meanTraits, hρ, h, hy₁, hy₂]
  norm_num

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

-- At the corner and final time, all three coordinate-normal derivatives are constrained.
example {T L : ℝ} {b : BoundaryValues} {u : Fields} (hT : 0 < T) (hL : 0 < L)
    (hb : BoundaryConditions T L b u) :
    derivWithin (fun x ↦ u.n T x (0, 1)) (Icc 0 L) L = 0 ∧
    derivWithin (fun y₁ ↦ u.n T L (y₁, 1)) unitInterval 0 = 0 ∧
    derivWithin (fun y₂ ↦ u.n T L (0, y₂)) unitInterval 1 = 0 := by
  have ht : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hx : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hface : L ∈ ({0, L} : Set ℝ) := by simp
  have hy₁ : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hy₂ : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hxy : ((0, 1) : ℝ × ℝ) ∈ traitSquare :=
    ⟨unitInterval.zero_mem, unitInterval.one_mem⟩
  exact ⟨(hb.cellSpace T ht (0, 1) hxy L hface).derivWithin (uniqueDiffOn_Icc hL L hx),
    (hb.cellAcidity T ht L hx 0 hy₁ 1 unitInterval.one_mem).derivWithin
      (uniqueDiffOn_Icc_zero_one 0 unitInterval.zero_mem),
    (hb.cellHypoxia T ht L hx 0 unitInterval.zero_mem 1 hy₂).derivWithin
      (uniqueDiffOn_Icc_zero_one 1 unitInterval.one_mem)⟩

-- Keep the vessel value, but replace the lactate profile by one with slope 1 at the far end.
example : ¬ BoundaryConditions 1 1 boundaryValues
    { boundaryFields with lactate := fun _ x ↦ 1 + x } := by
  intro hb
  have h₀ := hb.lactateFar 1 (by norm_num)
  have h₁ : HasDerivWithinAt (fun x : ℝ ↦ (1 : ℝ) + x) 1 (Icc 0 1) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).const_add 1).hasDerivWithinAt
  have hdiff := uniqueDiffOn_Icc_zero_one 1 unitInterval.one_mem
  have heq := h₀.derivWithin hdiff
  rw [h₁.derivWithin hdiff] at heq
  exact one_ne_zero heq

end DomainsTest.Biology.CancerGenomics.TumorPhenotypeSelection
