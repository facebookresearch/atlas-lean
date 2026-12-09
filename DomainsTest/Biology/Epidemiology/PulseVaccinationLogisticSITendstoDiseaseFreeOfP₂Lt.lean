/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Squared distance to the disease-free periodic solution

`DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt.distance`
derives convergence of the squared distance from both components of the global convergence
statement, for arbitrary nonnegative solutions satisfying its strict parameter inequalities.

`DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt.model` and
`DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt.fraction`
specify `A = 2`, `β₀ = σ = T = 1`, `g = 0`, and `p = 1 - exp(-3/2)`.
`DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt.infected`
checks the strict thresholds for this model and derives decay from a positive initial error.

## References

* J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
  dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (3),
  and Section 9.
-/

open Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt

/--
`DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt.distance`
derives convergence of squared distance from both component limits.
-/
public theorem distance (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    (hp₂ : P.p₂ T < p) (hp₁ : p < P.p₁ T) {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) :
    Tendsto (fun t => (S t - P.diseaseFree T p t) ^ 2 + (I t) ^ 2) atTop (𝓝 0) := by
  obtain ⟨hSlim, hIlim⟩ :=
    Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt.tendsto_diseaseFree_of_p₂_lt
      P hA hβ hσg hc hT hp₂ hp₁ h hS hI hS0
  simpa using (hSlim.pow 2).add (hIlim.pow 2)

private def model : Params := ⟨2, 1, 1, 0⟩

private noncomputable def fraction : ℝ := 1 - Real.exp (-(3 / 2))

private theorem infected {S I : ℝ → ℝ} (h : model.IsSolution 1 fraction S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    0 < (S 0 - model.diseaseFree 1 fraction 0) ^ 2 + (I 0) ^ 2 ∧
      Tendsto (fun t => (S t - model.diseaseFree 1 fraction t) ^ 2 + (I t) ^ 2) atTop (𝓝 0) := by
  have hp₂ : model.p₂ 1 < fraction := by
    norm_num [model, fraction, Params.p₂, Params.criticalLevel]
  have hp₁ : fraction < model.p₁ 1 := by
    norm_num [model, fraction, Params.p₁]
  refine ⟨by nlinarith [sq_nonneg (S 0 - model.diseaseFree 1 fraction 0)], ?_⟩
  exact distance model (by norm_num [model]) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model, Params.criticalLevel])
    (by norm_num) hp₂ hp₁ h hS hI hS0

end DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt
