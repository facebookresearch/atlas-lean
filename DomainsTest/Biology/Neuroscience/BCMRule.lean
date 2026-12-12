/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.BCMRule

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for quadratic BCM plasticity

A uniform two-outcome input takes values `1` and `2` in one coordinate. The theorem
supplies both modification zeros, depression, potentiation, integrability, the averaged
equations, moment nonnegativity, threshold positivity for an exponentially decaying solution,
the quasi-steady equilibrium equivalence, and scaling by two.

Sources: E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron
selectivity: orientation specificity and binocular interaction in visual cortex", Journal of
Neuroscience 2(1) (1982), 32–48, https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982;
N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual
cortical plasticity: statistical connections, stability conditions", Neural Networks 5(1)
(1992), 3–17, https://doi.org/10.1016/S0893-6080(05)80003-6.
-/

namespace DomainsTest.Biology.BCMRule

open MeasureTheory Matrix WantedExt.Biology.BCMRuleWanted

private noncomputable def μ : Measure (Fin 2) := (2 : ENNReal)⁻¹ • Measure.count

private instance : IsProbabilityMeasure μ := by
  constructor
  simpa [μ] using ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0)
    (by simp : (2 : ENNReal) ≠ ⊤)

private def input (ω : Fin 2) : Fin 1 → ℝ := fun _ => if ω = 0 then 1 else 2

private def weight : Fin 1 → ℝ := fun _ => 1

local notation "properties" =>
  quadratic_bcm_properties 1 μ input Measurable.of_discrete MemLp.of_discrete
    2 3 (25 / 18) (by norm_num) (by norm_num) (by norm_num)

example : modification 0 (9 / 5) = 0 ∧ modification (9 / 5) (9 / 5) = 0 ∧
    modification 1 (9 / 5) < 0 ∧ 0 < modification 2 (9 / 5) := by
  have h₁ := properties.1 1 (9 / 5) (by norm_num)
  have h₂ := properties.1 2 (9 / 5) (by norm_num)
  exact ⟨h₁.1, h₁.2.1, h₁.2.2.1 (by norm_num) (by norm_num), h₂.2.2.2 (by norm_num)⟩

example : Integrable (fun ω => (response weight (input ω)) ^ 2) μ ∧
    Integrable (fun ω => modification (response weight (input ω)) (9 / 5) • input ω) μ :=
  properties.2.1 weight (9 / 5)

private theorem second_moment : ∫ ω, (response weight (input ω)) ^ 2 ∂μ = 5 / 2 := by
  norm_num [μ, integral_smul_measure, integral_count, response, dotProduct, weight, input,
    Fin.sum_univ_succ]

private theorem steady_threshold : quasiSteadyThreshold μ input (25 / 18) weight = 9 / 5 := by
  norm_num [quasiSteadyThreshold, second_moment]

private theorem weight_average (θ : ℝ) :
    (∫ ω, modification (response weight (input ω)) θ • input ω ∂μ) =
      (fun _ : Fin 1 => (9 - 5 * θ) / 2) := by
  ext i
  simp [μ, integral_smul_measure, integral_count, response, dotProduct, weight, input,
    modification, Fin.sum_univ_succ]
  ring

example : (2 : ℝ) • weightField μ input 2 weight 1 = (fun _ => 2) ∧
    3 * thresholdField μ input 3 (25 / 18) weight 1 = 4 / 5 := by
  have h := properties.2.2.1 weight 1
  constructor
  · have hn : (9 - 5 : ℝ) / 2 = 2 := by norm_num
    simpa only [weight_average, mul_one, hn] using h.1
  · have hn : -(1 : ℝ) + 5 / 2 / (25 / 18) = 4 / 5 := by norm_num
    simpa only [second_moment, hn] using h.2

example : 0 ≤ ∫ ω, (response weight (input ω)) ^ 2 ∂μ :=
  properties.2.2.2.1 weight

private theorem decaying_solution :
    IsBCMSolution μ input 2 3 (25 / 18) 2 (fun _ => 0)
      (fun t => (9 / 5) * Real.exp (-t / 3)) := by
  intro t _
  constructor
  · simpa [weightField, response, modification] using
      hasDerivWithinAt_const t (Set.Ico 0 2) (0 : Fin 1 → ℝ)
  · have hd := (((hasDerivAt_id t).neg.div_const 3).exp.const_mul (9 / 5))
    convert hd.hasDerivWithinAt using 1 <;>
      simp [thresholdField, quasiSteadyThreshold, response]; ring

example : ∀ t ∈ Set.Ico (0 : ℝ) 2, 0 < (9 / 5) * Real.exp (-t / 3) := by
  exact properties.2.2.2.2.1 2 (by norm_num) (fun _ => 0)
    (fun t => (9 / 5) * Real.exp (-t / 3)) decaying_solution (by norm_num)

example : 0 ≤ quasiSteadyThreshold μ input (25 / 18) weight ∧
    thresholdField μ input 3 (25 / 18) weight (9 / 5) = 0 ∧
    thresholdField μ input 3 (25 / 18) weight 1 ≠ 0 := by
  have h := properties.2.2.2.2.2.1 weight
  refine ⟨h.1, (h.2 (9 / 5)).mpr steady_threshold.symm, ?_⟩
  intro hz
  have he := (h.2 1).mp hz
  norm_num [steady_threshold] at he

example : (∀ ω : Fin 2, response ((2 : ℝ) • weight) (input ω) =
      2 * response weight (input ω)) ∧
    quasiSteadyThreshold μ input (25 / 18) ((2 : ℝ) • weight) = 36 / 5 := by
  have h := properties.2.2.2.2.2.2 weight 2 (by norm_num)
  refine ⟨h.1, ?_⟩
  have hn : (2 : ℝ) ^ 2 * (9 / 5) = 36 / 5 := by norm_num
  simpa only [steady_threshold, hn] using h.2

end DomainsTest.Biology.BCMRule
