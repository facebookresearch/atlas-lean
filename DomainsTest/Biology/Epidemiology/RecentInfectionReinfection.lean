/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.RecentInfectionReinfection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Probability.Reliability.HazardRate

/-!
# Tests for recent infection and reinfection under partial protection

With a constant hazard `c`, the probability of part 1 is `e^{-c (a - w)} (1 - e^{-c w})`. The
model is not vacuous: on the product of two exponential laws of mean `1`, an infection time built
from the first coordinate, and a reinfection time and an activation time built from the second,
realize the hazard `1` from birth at time `-2`, a window of `w = 1` year before `T = 0`, the
protection `ρ = 1/2` and the activation rate `κ = 1`; part 1 then gives `e^{-1} (1 - e^{-1})`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Epidemiology.CumulativeHazardPrevalence

namespace DomainsTest.Biology.Epidemiology.RecentInfectionReinfection

open Domains.Biology.Epidemiology.RecentInfectionReinfection

-- With a constant hazard `c`, part 1 is `e^{-c (a - w)} (1 - e^{-c w})`.
example (c a w T : ℝ) (hw : 0 ≤ w) (hwa : w ≤ a) :
    (1 - probEverInfected (fun _ => c) (a - w) (T - w)) * probEverInfected (fun _ => c) w T =
      Real.exp (-(c * (a - w))) * (1 - Real.exp (-(c * w))) := by
  rw [(constant_hazard (hazard := fun _ => c) (sub_nonneg.2 hwa) fun _ _ => rfl).1,
    (constant_hazard (hazard := fun _ => c) hw fun _ _ => rfl).1]
  ring

-- An exponential variable `E` of mean `1` has the constant hazard rate `1` from time `0`.
private theorem expMeasure_hazard_one :
    ∀ t ∈ Ici (0 : ℝ), (expMeasure 1).real {E | E ≤ t} =
      ∫ u in (0 : ℝ)..t, 1 * (expMeasure 1).real {E | u < E} := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hcdf : ∀ x, 0 ≤ x → (expMeasure 1).real {E | E ≤ x} = 1 - Real.exp (-x) := by
    intro x hx
    rw [show {E : ℝ | E ≤ x} = Iic x from rfl, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp [hx]
  intro t ht
  rw [hcdf t ht, intervalIntegral.integral_congr (g := fun u => Real.exp (-u))]
  · rw [intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp, neg_zero,
      Real.exp_zero]
  · intro u hu
    rw [uIcc_of_le ht] at hu
    have hset : {E : ℝ | u < E} = {E | E ≤ u}ᶜ := by
      ext E
      simp
    simp only [one_mul]
    rw [hset, probReal_compl_eq_one_sub (s := {E : ℝ | E ≤ u}) measurableSet_Iic, hcdf u hu.1]
    ring

-- A hazard rate of a function of one coordinate of the product of two exponential laws.
private theorem hazard_comp {p : ℝ × ℝ → ℝ} (hp : MeasurePreserving p
    ((expMeasure 1).prod (expMeasure 1)) (expMeasure 1)) {f : ℝ → ℝ} (hf : Measurable f)
    {h : ℝ → ℝ} {b : ℝ} {S : Set ℝ}
    (hhaz : ∀ t ∈ S, (expMeasure 1).real {E | f E ≤ t} =
      ∫ u in b..t, h u * (expMeasure 1).real {E | u < f E}) :
    ∀ t ∈ S, ((expMeasure 1).prod (expMeasure 1)).real {ω | f (p ω) ≤ t} =
      ∫ u in b..t, h u * ((expMeasure 1).prod (expMeasure 1)).real {ω | u < f (p ω)} := by
  have hpre : ∀ s : Set ℝ, MeasurableSet s →
      ((expMeasure 1).prod (expMeasure 1)).real (p ⁻¹' s) = (expMeasure 1).real s := by
    intro s hs
    rw [measureReal_def, measureReal_def, hp.measure_preimage hs.nullMeasurableSet]
  intro t ht
  rw [show {ω | f (p ω) ≤ t} = p ⁻¹' {E | f E ≤ t} from rfl,
    hpre {E | f E ≤ t} (hf measurableSet_Iic), hhaz t ht]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show {ω | u < f (p ω)} = p ⁻¹' {E | u < f E} from rfl,
    hpre {E | u < f E} (hf measurableSet_Ioi)]

-- The model is not vacuous: concrete infection, reinfection and activation times satisfy every
-- hypothesis, and part 1 gives `e^{-1} (1 - e^{-1})`.
example : ∃ τ : ℝ × ℝ → ℝ, ((expMeasure 1).prod (expMeasure 1)).real
    {ω | 0 - 1 < τ ω ∧ τ ω ≤ 0} = Real.exp (-1) * (1 - Real.exp (-1)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  obtain ⟨τ₀, hτ₀, hτhaz⟩ := exists_measurable_hazard (hazard := fun _ => (1 : ℝ))
    (b := 0 - 2) (T := 0) (by norm_num) (fun _ _ => zero_le_one) intervalIntegrable_const
  obtain ⟨σ₀, hσ₀, hσhaz⟩ := exists_measurable_hazard (hazard := fun _ => (1 - 1 / 2) * (1 : ℝ))
    (b := 0 - 1) (T := 0) (by norm_num) (fun _ _ => by norm_num) intervalIntegrable_const
  refine ⟨fun ω => τ₀ ω.1, ?_⟩
  obtain ⟨h, -, -, -, -, -, -⟩ := recent_infection_and_reinfection
    (μ := (expMeasure 1).prod (expMeasure 1))
    (hazard := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (locallyIntegrable_const 1)
    (a := 2) (w := 1) (T := 0) (ρ := 1 / 2) (κ := 1) one_pos one_le_two
    ⟨by norm_num, by norm_num⟩ (τ := fun ω => τ₀ ω.1) (σ := fun ω => σ₀ ω.2) (X := fun ω => ω.2)
    (hτ₀.comp measurable_fst) (hσ₀.comp measurable_snd) measurable_snd
    (indepFun_prod hτ₀ hσ₀) (indepFun_prod hτ₀ measurable_id')
    (hazard_comp measurePreserving_fst hτ₀ hτhaz)
    (hazard_comp measurePreserving_snd hσ₀ hσhaz)
    (fun t ht => hazard_comp measurePreserving_snd measurable_id' expMeasure_hazard_one t ht)
  rw [h, (constant_hazard (hazard := fun _ => (1 : ℝ)) (by norm_num) fun _ _ => rfl).1,
    (constant_hazard (hazard := fun _ => (1 : ℝ)) zero_le_one fun _ _ => rfl).1]
  norm_num

end DomainsTest.Biology.Epidemiology.RecentInfectionReinfection
