/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Transport.IdealReactorResidenceTimes
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regression checks for the ideal reactor residence-time laws -/

open Chemistry.Transport Engineering.Process.CSTR MeasureTheory ProbabilityTheory Set
open scoped ENNReal

-- The zero-extended response vanishes before the step and at its onset.
example :
    (if 0 ≤ (-1 : ℝ) then solution 2 1 0 3 0 (-1) / 3 else 0) = 0 ∧
    solution 2 1 0 3 0 0 / 3 = 0 := by
  rw [solution_initial]
  norm_num

-- At one mean residence time the outlet fraction is 1 - e⁻¹, not the survival fraction.
example : solution 2 1 0 3 0 2 / 3 = cdf (expMeasure (1 / 2)) 2 := by
  calc
    solution 2 1 0 3 0 2 / 3 = 1 - Real.exp (-1) := by
      rw [solution_eq]
      norm_num
      ring
    _ = cdf (expMeasure (1 / 2)) 2 := by
      rw [cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num

-- The density is zero at negative times but strictly positive at zero and thereafter.
example : exponentialPDFReal (1 / 2) (-1) = 0 ∧ exponentialPDFReal (1 / 2) 0 = 1 / 2 ∧
    exponentialPDFReal (1 / 2) 2 = (1 / 2) * Real.exp (-1) := by
  norm_num [exponentialPDFReal, gammaPDFReal]

example : expMeasure (1 / 2) Set.univ = 1 ∧
    expMeasure (1 / 2) = volume.withDensity (fun t ↦ ENNReal.ofReal (exponentialPDFReal (1 / 2) t)) := by
  let := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨measure_univ, rfl⟩

-- A pointwise constraint on swept volume fixes the time even under a different sampling law.
example (P : Measure ℝ) [IsProbabilityMeasure P] (T : ℝ → ℝ) (h : ∀ ω, 2 * T ω = 4) :
    (∀ ω, T ω = 2) ∧ HasLaw T (Measure.dirac 2) P := by
  have hT : T = fun _ ↦ 2 := funext fun ω ↦ by
    have hw : T ω = 4 / 2 := (eq_div_iff (by norm_num)).2 (by rw [mul_comm]; exact h ω)
    norm_num at hw
    exact hw
  constructor
  · exact congrFun hT
  · rw [hT]
    exact ⟨aemeasurable_const, by simp⟩

-- The CDF includes the atom at 2; on the null singleton it has positive mass and no density.
example : cdf (Measure.dirac (2 : ℝ)) 1 = 0 ∧ cdf (Measure.dirac (2 : ℝ)) 2 = 1 ∧
    cdf (Measure.dirac (2 : ℝ)) 3 = 1 := by
  norm_num [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]

example : (Measure.dirac (2 : ℝ)) {2} = 1 ∧ ¬ Measure.dirac (2 : ℝ) ≪ volume := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have hnull : (Measure.dirac (2 : ℝ)) {2} = 0 := h (by simp)
  simp at hnull

-- For total volume 5 with 3 disconnected, the rate and delay use the swept volume 5 - 3.
example : (∫ t, t ∂expMeasure (1 / (5 - 3))) = 2 ∧
    (∫ t, t ∂Measure.dirac ((5 - 3 : ℝ) / 1)) = 2 := by
  constructor
  · rw [expMeasure, integral_id_gammaMeasure one_pos (by norm_num : (0 : ℝ) < 1 / (5 - 3))]
    norm_num
  · rw [integral_dirac]
    norm_num

-- A public client gets the two means at non-unit flow without knowing either proof.
example : (∫ t, t ∂expMeasure (1 / 2)) = 2 ∧ (∫ t, t ∂Measure.dirac (2 : ℝ)) = 2 := by
  obtain ⟨_, _, _, _, _, _, _, hstirred, hplug⟩ :=
    ideal_reactor_residence_time_laws.{0} (V := 6) (Q := 3) (by norm_num) (by norm_num)
  have hτ : (6 : ℝ) / 3 = 2 := by norm_num
  simpa only [hτ, one_div] using And.intro hstirred hplug
