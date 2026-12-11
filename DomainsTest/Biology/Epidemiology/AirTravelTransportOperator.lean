/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.AirTravelTransportOperator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for multinomial air-travel transport

Numerical consequences for three cities with populations twelve, two compartments
of sizes five and seven, and a positive half-unit time step. The outgoing vectors
are assumed to have the specified multinomial laws. Asymmetric traffic exercises
nonzero means, variances, distinct-destination covariance, compartment transport,
and population change. Symmetric traffic exercises conservation in expectation;
total cancellation is also checked pointwise.

Sources: V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron, A. Vespignani,
"Modeling the worldwide spread of pandemic influenza: baseline case and
containment interventions", PLoS Medicine 4(1) (2007) e13, Methods, "The Model",
https://doi.org/10.1371/journal.pmed.0040013.
-/

namespace DomainsTest.Biology.Epidemiology.AirTravelTransportOperator

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.Epidemiology.AirTravelTransportOperatorWanted
open scoped ProbabilityTheory

private def populations (_ : Fin 3) : ℕ := 12
private def compartments (_ : Fin 3) (m : Fin 2) : ℕ := if m = 0 then 5 else 7
private def asymmetricTraffic (j l : Fin 3) : ℝ :=
  if j = l then 0 else if j = 0 then 2 else 1
private def symmetricTraffic (j l : Fin 3) : ℝ := if j = l then 0 else 2

/-- Numerical moments and population changes for asymmetric traffic, on a probability
space whose outgoing vectors satisfy `hlaw`, including pointwise total cancellation. -/
public theorem asymmetric_transport {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (xi : Fin 3 → Fin 2 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ j m, HasLaw (fun ω l => xi j m l ω)
      (multinomialLaw (if m = 0 then 5 else 7)
        (fun l => travelProb (fun a b : Fin 3 => if a = b then 0 else if a = 0 then 2 else 1)
          (fun _ => 12) (1 / 2) j l)) μ) :
    μ[fun ω => (xi 0 0 1 ω : ℝ)] = 5 / 12 ∧
    Var[fun ω => (xi 0 0 1 ω : ℝ); μ] = 55 / 144 ∧
    cov[fun ω => (xi 0 0 1 ω : ℝ), fun ω => (xi 0 0 2 ω : ℝ); μ] = -(5 / 144) ∧
    μ[transportOperator xi 0 0] = -(5 / 12) ∧
    (∑ m, μ[transportOperator xi 0 m]) = -1 ∧
    (∑ m, μ[transportOperator xi 1 m]) = 1 / 2 ∧
    (∀ ω, (∑ j, ∑ m, transportOperator xi j m ω) = 0) := by
  have hN : ∀ j, 0 < populations j := by intro j; norm_num [populations]
  have hw : ∀ j l, 0 ≤ asymmetricTraffic j l := by
    intro j l
    unfold asymmetricTraffic
    split_ifs <;> norm_num
  have hd : ∀ j, asymmetricTraffic j j = 0 := by intro j; simp [asymmetricTraffic]
  have hc : ∀ j, ∑ l, asymmetricTraffic j l * (1 / 2) ≤ (populations j : ℝ) := by
    intro j
    fin_cases j <;> norm_num [asymmetricTraffic, populations, Fin.sum_univ_three]
  have hX : ∀ j, ∑ m, compartments j m = populations j := by
    intro j
    norm_num [compartments, populations, Fin.sum_univ_two]
  have h := transport_moments populations asymmetricTraffic (1 / 2) compartments
    hN hw hd (by norm_num) hc hX μ xi hlaw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2⟩
  · convert h.1 0 0 1 using 1
    norm_num [asymmetricTraffic, populations, compartments]
  · convert h.2.1 0 0 1 using 1
    norm_num [travelProb, asymmetricTraffic, populations, compartments]
  · convert h.2.2.1 0 0 1 2 (by decide) using 1
    norm_num [travelProb, asymmetricTraffic, populations, compartments]
  · convert h.2.2.2.1 0 0 using 1
    norm_num [asymmetricTraffic, populations, compartments, Fin.sum_univ_three]
  · convert h.2.2.2.2.1 0 using 1
    norm_num [asymmetricTraffic, Fin.sum_univ_three]
  · convert h.2.2.2.2.1 1 using 1
    norm_num [asymmetricTraffic, Fin.sum_univ_three]

/-- Conservation for symmetric traffic, on a probability space whose outgoing
vectors satisfy `hlaw`: each city in expectation and the total pointwise. -/
public theorem symmetric_conservation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (xi : Fin 3 → Fin 2 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ j m, HasLaw (fun ω l => xi j m l ω)
      (multinomialLaw (if m = 0 then 5 else 7)
        (fun l => travelProb (fun a b : Fin 3 => if a = b then 0 else 2)
          (fun _ => 12) (1 / 2) j l)) μ) :
    (∀ j, (∑ m, μ[transportOperator xi j m]) = 0) ∧
    (∀ ω, (∑ j, ∑ m, transportOperator xi j m ω) = 0) := by
  have hN : ∀ j, 0 < populations j := by intro j; norm_num [populations]
  have hw : ∀ j l, 0 ≤ symmetricTraffic j l := by
    intro j l
    unfold symmetricTraffic
    split_ifs <;> norm_num
  have hd : ∀ j, symmetricTraffic j j = 0 := by intro j; simp [symmetricTraffic]
  have hc : ∀ j, ∑ l, symmetricTraffic j l * (1 / 2) ≤ (populations j : ℝ) := by
    intro j
    fin_cases j <;> norm_num [symmetricTraffic, populations, Fin.sum_univ_three]
  have hX : ∀ j, ∑ m, compartments j m = populations j := by
    intro j
    norm_num [compartments, populations, Fin.sum_univ_two]
  have hsym : ∀ j l, symmetricTraffic j l = symmetricTraffic l j := by
    intro j l
    simp [symmetricTraffic, eq_comm]
  have h := transport_moments populations symmetricTraffic (1 / 2) compartments
    hN hw hd (by norm_num) hc hX μ xi hlaw
  exact ⟨h.2.2.2.2.2.1 hsym, h.2.2.2.2.2.2⟩

end DomainsTest.Biology.Epidemiology.AirTravelTransportOperator
